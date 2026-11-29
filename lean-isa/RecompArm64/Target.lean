import Arm.Exec
import RecompilerCore

/-!
# The ARM64 target over LNSym (docs/recompiler-core.md §2.1)

The `Isa` and `Target` instances that every ARM64 template group (2a–2d) proves against.

**Register assignment** (fixed; nothing computed):

| Native | Use |
|---|---|
| X0–X12 | φ_0 … φ_12 (`regMap k = X k`) |
| X13–X15 | template scratch |
| X16, X17 | reserved for long branches (veneers) |
| X19 | ϱ (`gasReg`) |
| X20 | B, the PVM region base (`memBaseReg`) |
| X21 | T, the page-table base (`permBaseReg`) |
| X22 | the djump table base (`djumpBaseReg`) |
| X23 | the context block base (see the note on `ctxBaseReg`) |
| X30 | link register for `BL` to shared stubs |
| X18, X29, SP (31) | never used |

**`Cfg s`** is `read_err s = .None`: LNSym's `stepi` only steps an error-free state.

**`CodeAt s a bs`**: `bs` is a whole number of 4-byte words, and LNSym's program map holds, at
`a + 4k`, the little-endian word of `bs[4k..4k+4)`.
-/

namespace Recomp.Arm64

open RecompilerCore

/-! ## Registers -/

/-- `X n` as LNSym's 5-bit register index. -/
abbrev X (n : Nat) : BitVec 5 := BitVec.ofNat 5 n

/-- φ_k lives in `X k`. -/
def regMap (k : Fin 13) : BitVec 5 := X k.val

def gasReg : BitVec 5 := X 19
def memBaseReg : BitVec 5 := X 20
def permBaseReg : BitVec 5 := X 21
def djumpBaseReg : BitVec 5 := X 22
/-- Not a `Target` field: the frozen interface has no context-base register (see the open
    question in the PR / message to @parent). Used only by exit stubs (groups 2b–2d). -/
def ctxBaseReg : BitVec 5 := X 23
def scratch0 : BitVec 5 := X 13
def scratch1 : BitVec 5 := X 14
def scratch2 : BitVec 5 := X 15
def linkReg : BitVec 5 := X 30

/-! ## Code in LNSym's program map -/

/-- The little-endian 32-bit word made of `bs[4k..4k+4)` (missing bytes read as 0; `CodeAt` only
    uses whole words). -/
def leWord (bs : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  bs.getD (4 * k + 3) 0 ++ bs.getD (4 * k + 2) 0 ++ bs.getD (4 * k + 1) 0 ++ bs.getD (4 * k) 0

/-- `bs` (a whole number of words) is fetched from address `a` on: LNSym's program map holds word
    k of `bs` at `a + 4k`. -/
def CodeAt (s : ArmState) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  bs.length % 4 = 0 ∧
    ∀ k, 4 * k + 4 ≤ bs.length → fetch_inst (a + BitVec.ofNat 64 (4 * k)) s = some (leWord bs k)

/-! ## The instances -/

/-- LNSym as an `Isa`: `stepi`, `read_pc`, 64-bit GPR reads, byte reads of memory, and the
    program map for code. -/
abbrev isa : Isa where
  State := ArmState
  Reg := BitVec 5
  step := stepi
  pc := read_pc
  gpr s r := read_gpr 64 r s
  readByte s a := read_mem a s
  CodeAt := CodeAt

/-- The ARM64 target. `Cfg`: no error recorded. -/
abbrev target : Target where
  isa := isa
  regMap := regMap
  gasReg := gasReg
  memBaseReg := memBaseReg
  permBaseReg := permBaseReg
  djumpBaseReg := djumpBaseReg
  Cfg s := read_err s = StateError.None

/-! ## Well-formedness (H4) -/

theorem regMap_toNat (k : Fin 13) : (regMap k).toNat = k.val := by
  have := k.isLt
  simp [regMap, X]
  omega

theorem regMap_lt (k : Fin 13) : (regMap k).toNat < 13 := by
  rw [regMap_toNat]; exact k.isLt

theorem regMap_injective : Function.Injective regMap := by
  intro k l h
  apply Fin.ext
  rw [← regMap_toNat k, ← regMap_toNat l, h]

theorem regMap_ne_of_ge {k : Fin 13} {r : BitVec 5} (h : 13 ≤ r.toNat) : regMap k ≠ r := by
  intro e; have := regMap_lt k; rw [e] at this; omega

theorem wellFormed : target.WellFormed := by
  refine ⟨regMap_injective, fun k => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact regMap_ne_of_ge (by decide)
    | exact fun h => absurd (congrArg BitVec.toNat h)
        (by simp [target, isa, gasReg, memBaseReg, permBaseReg, djumpBaseReg, X])

/-! ## Template obligations at assembly level

A template is a Lean function from the compiler's context to a list of instructions, as LNSym's
decoder sees them (`ArmInst`). Template proofs never look at bit patterns: they assume each
fetched word *decodes* to the intended instruction. The encoder theorem (encoder child) supplies
exactly that for the Rust encoder's output, and `templateOKOn_of_asm` combines the two. -/

/-- The words at `a, a + 4, …` decode (with LNSym's `decode_raw_inst`) to `xs`. -/
def AsmAt (s : ArmState) (a : BitVec 64) (xs : List ArmInst) : Prop :=
  ∀ k (h : k < xs.length), ∃ w, fetch_inst (a + BitVec.ofNat 64 (4 * k)) s = some w ∧
    decode_raw_inst w = some xs[k]

/-- `TemplateOK` restricted to the instructions satisfying `Rows`, with the code given as bytes.
    `TemplateOK target B` is `TemplateOKOn B (fun _ => True)`; the integrator assembles it from
    one `TemplateOKOn` per group. -/
def TemplateOKOn (B : Backend) (Rows : PVM.Instr → Prop) : Prop :=
  ∀ (L : Layout) P i c, Rows c.ins → CtxFor L (B.panicStub L) P i c →
    ∀ s gas φ μ, target.isa.CodeAt s (L.entryL i) (B.emitInstr c) → StubsAt target L B s →
      AtPvm target L s i gas true φ μ →
      ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s)

/-- **TemplateOKAsm**: the same obligation, with the code given as decoded instructions.
    `emit c` is the template's instruction list for context `c` (stubs as in `B`). -/
def TemplateOKAsmOn (B : Backend) (Rows : PVM.Instr → Prop) (emit : Ctx → List ArmInst) : Prop :=
  ∀ (L : Layout) P i c, Rows c.ins → CtxFor L (B.panicStub L) P i c →
    ∀ s gas φ μ, AsmAt s (L.entryL i) (emit c) → StubsAt target L B s →
      AtPvm target L s i gas true φ μ →
      ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s)

/-- Little-endian bytes of one word. -/
def leBytes (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- **The generic lemma** (statement). `E` is the encoder's instruction type, `lnsymOf` its
    logic-free bridge to LNSym's `ArmInst`, `encode` the Aeneas translation of the Rust encoder.
    If LNSym decodes every encoding back (`henc`, the encoder theorem) and the backend's bytes
    for `Rows` are the encodings of `emitAsm c`, then the assembly-level obligation gives the
    byte-level one. -/
def templateOKOn_of_asm : Prop :=
  ∀ {E : Type} (lnsymOf : E → ArmInst) (encode : E → BitVec 32),
    (∀ x, decode_raw_inst (encode x) = some (lnsymOf x)) →
    ∀ (B : Backend) (Rows : PVM.Instr → Prop) (emitAsm : Ctx → List E),
      (∀ c, Rows c.ins → B.emitInstr c = (emitAsm c).flatMap (fun x => leBytes (encode x))) →
      TemplateOKAsmOn B Rows (fun c => (emitAsm c).map lnsymOf) → TemplateOKOn B Rows

end Recomp.Arm64
