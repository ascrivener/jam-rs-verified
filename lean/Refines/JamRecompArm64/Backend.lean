import Bridge.JamRecompArm64
import Bridge.JamPvm.Instr
import Bridge.JamPvm.Program
import Recomp.Core.Obligations

/-!
# The ARM64 backend, placement, and the compiler's statement (docs/recompiler-core.md §3.4)

* `place m b`: the layout of compiled module `m` at the runtime's bases `b`. Absolute addresses are
  `codeBase + offset`; an index beyond the entry tables gets the panic stub. Nothing else is
  computed. The runtime implements this in Rust, proved equal to it (piece 4).
* `BasesOK m b`: what the runtime's checked constructor guarantees about the bases.
* `arm64Backend`: the backend of the recompiler core, built from the Aeneas translations of the
  template emitters and the encoder. A context's absolute addresses become offsets by subtracting
  `codeBase`, and `near` is recomputed from the code length (decision D7). This is the backend's
  definition, not a bridge: `compile_spec` proves that the compiler's code bytes are its output.
* `CompileSpec`: the compiler's theorem, as approved by @parent. It is proved as
  `Refines.JamRecompArm64.Lay.compile_spec` (`Refines/JamRecompArm64/CompileSpec.lean`).
-/

namespace Refines.JamRecompArm64

open Aeneas Aeneas.Std jam_recomp_arm64 RecompilerCore Bridge.Recomp

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Placement -/

/-- The bases the runtime chooses. -/
structure Bases where
  codeBase : BitVec 64
  memBase : BitVec 64
  permBase : BitVec 64
  ctxBase : BitVec 64
  djumpBase : BitVec 64
  exitAddr : BitVec 64

/-- The absolute address of a code offset. -/
def abs (b : Bases) (o : Nat) : BitVec 64 := b.codeBase + BitVec.ofNat 64 o

/-- The layout of `m` at `b`. -/
def place (m : ModuleL) (b : Bases) : Layout where
  code := m.code
  codeBase := b.codeBase
  memBase := b.memBase
  permBase := b.permBase
  ctxBase := b.ctxBase
  djumpBase := b.djumpBase
  djumpTable := m.djump.map (abs b)
  entryL i := abs b (m.entryL.getD i m.stubs.panic)
  entryC i := abs b (m.entryC.getD i m.stubs.panic)
  exitAddr := b.exitAddr
  callAddr := abs b m.stubs.call

/-- The runtime's checked constructor accepts `b` for `m` only when the regions are disjoint, the
    return address is outside the code, and the code base is 4-byte aligned (instruction fetch). -/
def BasesOK (m : ModuleL) (b : Bases) : Prop :=
  LayoutDisjoint (place m b) ∧ ExitOutsideCode (place m b) ∧ b.codeBase.toNat % 4 = 0

/-! ## The backend -/

/-- The little-endian bytes of one instruction word. -/
def leBytes (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- The value of a result, or a default (every emitter and `encode` is proved total). -/
def okOr {α : Type} (r : Result α) (d : α) : α :=
  if h : ∃ a, r = .ok a then Classical.choose h else d

/-- The bytes of a list of instructions. -/
def bytesOf (xs : alloc.vec.Vec encode.Inst) : List (BitVec 8) :=
  xs.val.flatMap fun x => leBytes (okOr (encode.encode x) 0#u32).bv

def emptyVec {α : Type} : alloc.vec.Vec α := alloc.vec.Vec.new α

/-- Short branch forms are allowed: the code is at most `NEAR_LIMIT` = 2^20 bytes. -/
def nearOf (L : Layout) : Bool := decide (L.code.length ≤ 2 ^ 20)

/-- The stub offsets (constants of the stub group). -/
def stubsConst : module.StubOffsets := okOr templates.stub_offsets ⟨0#u64, 0#u64, 0#u64, 0#u64⟩

/-- An absolute address as a code offset. -/
def off (L : Layout) (a : BitVec 64) : U64 := ⟨a - L.codeBase⟩

/-- The Rust instruction whose jam-lean image is `ins` (unique by `instr_toLean_injective`). -/
def rustInstr (ins : PVM.Instr) : Option jam_pvm.instr.Instr :=
  if h : ∃ r, Bridge.Pvm.Instr.toLean r = ins then some (Classical.choose h) else none

/-- The emitter context of a template context. -/
def ctxOf (c : Ctx) : module.EmitCtx where
  «at» := off c.layout (c.layout.entryL c.i)
  cont := off c.layout c.contAddr
  target := off c.layout c.target
  i := ⟨BitVec.ofNat 32 c.i⟩
  term := c.term
  near := nearOf c.layout
  stubs := stubsConst
  djump_len := ⟨BitVec.ofNat 64 c.layout.djumpTable.length⟩

/-- The emitter context of the charge sequence of index `i`. -/
def chargeCtxOf (L : Layout) (i : Nat) : module.EmitCtx where
  «at» := off L (L.entryC i)
  cont := off L (L.entryL i)
  target := 0#u64
  i := ⟨BitVec.ofNat 32 i⟩
  term := false
  near := nearOf L
  stubs := stubsConst
  djump_len := ⟨BitVec.ofNat 64 L.djumpTable.length⟩

/-- **The ARM64 backend.** -/
def arm64Backend : Backend where
  emitInstr c := match rustInstr c.ins with
    | some r => bytesOf (okOr (templates.emit r (ctxOf c)) emptyVec)
    | none => []
  emitCharge L i cost :=
    bytesOf (okOr (templates.emit_charge ⟨BitVec.ofNat 64 cost⟩ (chargeCtxOf L i)) emptyVec)
  stubs L := bytesOf (okOr (templates.emit_stubs (nearOf L)) emptyVec)
  stubBase L := L.codeBase
  panicStub L := L.codeBase + stubsConst.panic.bv

/-! ## The compiler's statement -/

/-- **`compile_spec`** (statement approved by @parent; proved as `Lay.compile_spec`). For every blob, `compile`
    returns without panicking a module that, placed at any bases the runtime accepts, is laid out
    as the recompiler core requires for the ARM64 backend. Hypothesis: `h64` (64-bit target), as
    for every `jam-pvm` theorem. `compile_total` is its corollary. -/
def CompileSpec : Prop :=
  ∀ (blob : Slice U8), 2 ^ 32 < Usize.max →
    compile.compile blob ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      LayoutSpec (place (moduleOf m) b) arm64Backend (Bridge.Pvm.byteArray blob) ⦄

end

end Refines.JamRecompArm64
