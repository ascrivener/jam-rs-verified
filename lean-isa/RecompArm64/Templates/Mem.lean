import RecompArm64.Templates.MemInsts
import Spec.Recomp.Mem

/-!
# ARM64 memory templates (group 2b): the template, the slow path's contract, the obligation

Approved statements (docs/recomp-mem.md §4). jam-lean is used only through `Spec`
(`Spec/Recomp/Mem.lean`: `accOf`, `accessExc`, `freeStep_of_accOf`).

* `SlowPathOK`: the contract of the shared slow-path stub. Its exception cases are stated with
  `Spec.Recomp.accessExc`, which is jam-lean's ε^μ for the access itself; this is the approved
  `firstBad`/`excResult` form (the two agree by `Spec.Pvm.memoryException_range`).
* `emitMem`: the template of every memory row, from its access (`accOf`).
* `MemTemplateOK`: frozen `TemplateOK` for the memory rows at assembly level (as 2a's
  `TemplateOKAsmOn`), with `LayoutDisjoint L`, contiguity (`contAddr` is the next byte) and
  `SlowPathOK` as hypotheses.
-/

namespace Recomp.Arm64.Mem

open RecompilerCore Spec.Recomp

/-! ## The slow path's contract -/

/-- Ψ's exit for an exception `e` (`none` ☇, `some p` F at p) during the step at `i`: ☇ with
    ı = 0, ϱ̃ = ⊥; F with ı = i, ϱ̃ = ⊤ (memory rows are not terminators). φ, μ, ϱ as before the
    step (`Spec.Pvm.finalState_panic`/`_fault`). -/
def excExit (i : Nat) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) : Option Nat → PVM.Result
  | none => ⟨.panic, 0, gas, false, φ, μ⟩
  | some p => ⟨.fault (UInt64.ofNat p), i, gas, true, φ, μ⟩

/-- **SlowPathOK** for the stub entries `entry n w` of layout `L`.

Inputs (set by the template before calling `entry n w`): X13 = a < 2^32, X14 = ı, X15 = the value
to store (stores only), X30 = the return address. φ, ϱ and the bases are as in `AtPvm`.

Result, by jam-lean's ε^μ for the access of `n` octets at `a` (`accessExc`):
* ▸: back at X30 with `Fixed`, the program map, φ and X19–X28 unchanged; a load returns `ℰ⁻¹(μ[a..a+n))` in X15
  with μ unchanged; a store leaves the region representing `μ.writeN a (ℰ_n v)`;
* ☇ or F: at the exit, representing `excExit`.
Every step stays off `exitAddr` before the last and writes only the region and the context block
(`Segment`). -/
def SlowPathOK (L : Layout) (entry : Nat → Bool → BitVec 64) : Prop :=
  ∀ n w, (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) →
  ∀ (s : ArmState) (a i : Nat) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) (v ret : BitVec 64),
    a < 2 ^ 32 → i < 2 ^ 32 →
    read_pc s = entry n w →
    Fixed target L s → RegsRel target s φ → MemRel target L s μ →
    read_gpr 64 gasReg s = gas.toBitVec →
    read_gpr 64 (X 13) s = BitVec.ofNat 64 a → read_gpr 64 (X 14) s = BitVec.ofNat 64 i →
    (w = true → read_gpr 64 (X 15) s = v) → read_gpr 64 linkReg s = ret →
    ∃ m, 0 < m ∧ Segment target L s m ∧
      match accessExc μ w a n with
      | none =>
        read_pc (target.isa.run m s) = ret ∧ Fixed target L (target.isa.run m s) ∧
        (∀ x, fetch_inst x (target.isa.run m s) = fetch_inst x s) ∧
        RegsRel target (target.isa.run m s) φ ∧
        (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
          read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s) ∧
        (if w then
          MemRel target L (target.isa.run m s) (μ.writeN a (PVM.Num.encodeLE n v.toNat))
        else
          MemRel target L (target.isa.run m s) μ ∧
          read_gpr 64 (X 15) (target.isa.run m s) =
            BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN a n)))
      | some e => AtExit target L (target.isa.run m s) (excExit i gas φ μ e)

/-! ## The template -/

/-- Bits `[16k, 16k + 16)` of a 64-bit value. -/
def chunk (v : BitVec 64) (k : Nat) : BitVec 16 := v.extractLsb' (16 * k) 16

/-- The stub entry index of (n, w): entries are 8 bytes apart (`mem_slow + 8j`). -/
def slowIndex (n : Nat) (w : Bool) : Nat :=
  (match n with | 1 => 0 | 2 => 1 | 4 => 2 | _ => 3) + (if w then 4 else 0)

/-- X13 := a = (φ_base + off) mod 2^32 (zero-extended). -/
def addrCode (acc : Acc) : List ArmInst :=
  match acc.base with
  | some b => [movz (X 14) 0 (chunk acc.off.toBitVec 0), movk (X 14) 1 (chunk acc.off.toBitVec 1),
      addRegW (X 13) (regMap b) (X 14)]
  | none => [movz (X 13) 0 (chunk acc.off.toBitVec 0), movk (X 13) 1 (chunk acc.off.toBitVec 1)]

/-- X15 := v for an immediate store. -/
def valCode (acc : Acc) : List ArmInst :=
  match acc.kind with
  | .storeImm v => movConst (X 15) v.toBitVec
  | _ => []

/-- Instructions before the page check. -/
def preLen (acc : Acc) : Nat := (valCode acc).length + (addrCode acc).length

/-- The page check: one page and no 2^32 wrap; omitted for one octet. `δ` is the word offset
    from the `B.HS` to the slow label. -/
def checkCode (acc : Acc) (δ : Nat) : List ArmInst :=
  if acc.n = 1 then []
  else [addImm (X 14) (X 13) (BitVec.ofNat 12 (acc.n - 1)), logReg 2#2 0#1 (X 14) (X 14) (X 13),
    cmpImm (X 14) 1#12 1#1, bCond 0b0010#4 (BitVec.ofNat 19 δ)]

/-- The permission check (X14 := perm[a >> 12]); `δ` is the word offset from the branch. -/
def permCode (acc : Acc) (δ : Nat) : List ArmInst :=
  [lsrImm (X 14) (X 13) 12#6, ldstReg 0#2 1#2 (X 14) permBaseReg (X 14)] ++
  (if acc.w then [cmpImm (X 14) 2#12 0#1, bCond 0b0001#4 (BitVec.ofNat 19 δ)]
   else [cbzW (X 14) (BitVec.ofNat 19 δ)])

/-- The native access at B + a. -/
def accessInst (acc : Acc) : ArmInst :=
  match acc.kind with
  | .load d false => ldstReg (sizeOf acc.n) 1#2 (regMap d) memBaseReg (X 13)
  | .load d true => ldstReg (sizeOf acc.n) 2#2 (regMap d) memBaseReg (X 13)
  | .storeReg a => ldstReg (sizeOf acc.n) 0#2 (regMap a) memBaseReg (X 13)
  | .storeImm _ => ldstReg (sizeOf acc.n) 0#2 (X 15) memBaseReg (X 13)

/-- The position-independent far jump from `here` to `t` through X16 and X17 (the encoder's
    `jump_far`): `ADR X16, #0 ; MOVZ/MOVK X17, #(t − here) ; ADD X16, X16, X17 ; BR X16`. -/
def farJump (here t : BitVec 64) : List ArmInst :=
  [adr (X 16) 0#21, movz (X 17) 0 (chunk (t - here) 0), movk (X 17) 1 (chunk (t - here) 1),
   movk (X 17) 2 (chunk (t - here) 2), movk (X 17) 3 (chunk (t - here) 3),
   addReg (X 16) (X 16) (X 17), brReg (X 16)]

/-- The call to the slow path from `here` to `t`: `BL` for near code, else `ADR X30` (the return
    address, 8 instructions on) and the far jump. -/
def callCode (near : Bool) (here t : BitVec 64) : List ArmInst :=
  if near then [blImm (bField (t - here))]
  else [adr linkReg (BitVec.ofNat 21 32)] ++ farJump (here + 4#64) t

/-- Before the call: a register store's value into X15. -/
def argCode (acc : Acc) : List ArmInst :=
  match acc.kind with
  | .storeReg a => [lsrImm (X 15) (regMap a) 0#6]
  | _ => []

/-- After the call: the loaded value into φ_d, sign-extended for signed loads. -/
def fixCode (acc : Acc) : List ArmInst :=
  match acc.kind with
  | .load d false => [lsrImm (regMap d) (X 15) 0#6]
  | .load d true => [lslImm (regMap d) (X 15) (BitVec.ofNat 6 (64 - 8 * acc.n)),
      asrImm (regMap d) (regMap d) (BitVec.ofNat 6 (64 - 8 * acc.n))]
  | _ => []

/-- The fast part's length, up to and including `B end`. The slow label is at this index. -/
def fastLen (acc : Acc) : Nat :=
  preLen acc + (checkCode acc 0).length + (permCode acc 0).length + 2

/-- The slow part's length. -/
def slowLen (near : Bool) (acc : Acc) : Nat :=
  2 + (argCode acc).length + (callCode near 0 0).length + (fixCode acc).length

/-- The address of the call instruction of the slow tail. -/
def callAt (base : BitVec 64) (acc : Acc) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * (fastLen acc + 2 + (argCode acc).length))

/-- **The memory template** for the row with access `acc` at index `i`, placed at `base`, calling
    the slow-path entries `slowEntry`. Branch offsets are in words, from the branch. -/
def memCode (near : Bool) (slowEntry : Nat → Bool → BitVec 64) (base : BitVec 64) (i : Nat)
    (acc : Acc) : List ArmInst :=
  let p := preLen acc
  let c := (checkCode acc 0).length
  let q := (permCode acc 0).length
  let f := fastLen acc
  valCode acc ++ addrCode acc ++
  checkCode acc (f - (p + c - 1)) ++
  permCode acc (f - (p + c + q - 1)) ++
  [accessInst acc, bImm (BitVec.ofNat 26 (slowLen near acc + 1))] ++
  [movz (X 14) 0 (chunk (BitVec.ofNat 64 i) 0), movk (X 14) 1 (chunk (BitVec.ofNat 64 i) 1)] ++
  argCode acc ++ callCode near (callAt base acc) (slowEntry acc.n acc.w) ++ fixCode acc

/-- The template of a context: the memory template if the row is a memory row. `near` is decided
    from the code size, as the backend does. -/
def emitMem (slowEntry : Layout → Nat → Bool → BitVec 64) (c : Ctx) : List ArmInst :=
  match accOf c.ins with
  | some acc => memCode (decide (c.layout.code.length ≤ 2 ^ 20)) (slowEntry c.layout)
      (c.layout.entryL c.i) c.i acc
  | none => []

/-! ## The obligation -/

/-- In near code, the slow entry is in `BL` range of the call. A layout fact: both addresses are
    word-aligned offsets into code of at most 2^20 bytes; discharged at integration. -/
def CallFits (L : Layout) (slowEntry : Layout → Nat → Bool → BitVec 64) (c : Ctx) : Prop :=
  ∀ acc, accOf c.ins = some acc → L.code.length ≤ 2 ^ 20 →
    bFits (slowEntry L acc.n acc.w - callAt (L.entryL c.i) acc) = true

/-- **MemTemplateOK**: frozen `TemplateOK` for the memory rows, at assembly level, given
    `LayoutDisjoint L`, that a non-terminator continues at the next byte, the slow path's
    contract, `i < 2^32` (pending @parent: the emitter context's ı is a u32) and `CallFits`. -/
def MemTemplateOK (B : Backend) (slowEntry : Layout → Nat → Bool → BitVec 64) : Prop :=
  ∀ (L : Layout) P i c, (accOf c.ins).isSome → CtxFor L (B.panicStub L) P i c →
    (∀ k, k < (emitMem slowEntry c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) →
    L.CodeHas (B.stubBase L) (B.stubs L) → ExitOutsideCode L → LayoutDisjoint L →
    c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitMem slowEntry c).length) →
    SlowPathOK L (slowEntry L) → i < 2 ^ 32 → CallFits L slowEntry c →
    ∀ s gas φ μ, AsmAt s (L.entryL i) (emitMem slowEntry c) → StubsAt target L B s →
      AtPvm target L s i gas true φ μ →
      ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s)

end Recomp.Arm64.Mem
