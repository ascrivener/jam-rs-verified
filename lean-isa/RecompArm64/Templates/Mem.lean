import RecompArm64.Step
import Spec.JamPvm.ExecMem

/-!
# Group 2b (memory): statements for review (no proofs)

* The native memory relation is the core's `MemRel` (merged) plus `LayoutDisjoint` (new as a
  hypothesis of the per-target obligations).
* `SlowPathOK`: the contract of the shared slow-path stub.
* `MemTemplateOK`: the per-row obligation. It is `TemplateOK` (frozen, `Recomp/Core/Obligations`)
  restricted to the rows `Rows`, at assembly level as in 2a's `TemplateOKAsmOn`, with two added
  hypotheses: `LayoutDisjoint L`, and `SlowPathOK` for the stub the template calls.
-/

namespace Recomp.Arm64.Mem

open RecompilerCore

/-! ## jam-lean's side, target-neutral (to go in `lean/Spec/Recomp/Mem.lean`) -/

/-- The first offset `k < n` whose address `(a + k) mod 2^32` is not accessible for a read
    (`w = false`) or a write (`w = true`). By `Spec.Pvm.memoryException_range`, ε^μ of an access
    of `n` octets at raw index `A` is `none` when this is `none` for `a = A mod 2^32`, and
    `exceptionAt ((a + k) mod 2^32)` when it is `some k`. -/
def firstBad (μ : PVM.Memory) (w : Bool) (a n : Nat) : Option Nat :=
  (List.range n).find? (fun k => !Spec.Pvm.accessible μ w ((a + k) % 2 ^ 32))

/-- Ψ's exit for a memory exception at address `q < 2^32` during the step at `i`: ☇ with ı = 0,
    ϱ̃ = ⊥ below 2^16; otherwise F at q's page base with ı = i, ϱ̃ = ⊤ (memory rows are not
    terminators). φ and μ are those before the step (`Spec.Pvm.finalState_panic`/`_fault`). -/
def excResult (i : Nat) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) (q : Nat) : PVM.Result :=
  if q < 2 ^ 16 then ⟨.panic, 0, gas, false, φ, μ⟩
  else ⟨.fault (UInt64.ofNat (4096 * (q / 4096))), i, gas, true, φ, μ⟩

/-! ## The slow path's contract -/

/-- The access widths. -/
def Width (n : Nat) : Prop := n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8

/-- **SlowPathOK** for the stub entries `entry n w` of layout `L`.

Inputs (set by the template before `BL entry n w`): X13 = a = A mod 2^32 (zero-extended),
X14 = ı, X15 = the value to store (stores only), X30 = the return address. The PVM registers,
ϱ and the bases are as in `AtPvm`.

Result, by jam-lean's ε^μ for the access of `n` octets at `a`:
* every octet accessible: back at X30 with φ, ϱ and every register X19–X28 unchanged (so
  `Fixed` still holds); a load returns `ℰ⁻¹(μ[a..a+n))` zero-extended in X15 with μ unchanged;
  a store leaves the region representing `μ.writeN a (ℰ_n v)`;
* otherwise: at the exit, representing `excResult` for the first inaccessible address.
Only X13–X17, X30 and the flags may change. Every step stays in the code (no arrival at
`exitAddr` before the exit) and writes only the region and the context block (`Segment`). -/
def SlowPathOK (L : Layout) (entry : Nat → Bool → BitVec 64) : Prop :=
  ∀ n w, Width n →
  ∀ (s : ArmState) (a i : Nat) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) (v ret : BitVec 64),
    a < 2 ^ 32 → i < 2 ^ 32 →
    read_pc s = entry n w →
    Fixed target L s → RegsRel target s φ → MemRel target L s μ →
    read_gpr 64 gasReg s = gas.toBitVec →
    read_gpr 64 (X 13) s = BitVec.ofNat 64 a → read_gpr 64 (X 14) s = BitVec.ofNat 64 i →
    (w = true → read_gpr 64 (X 15) s = v) → read_gpr 64 linkReg s = ret →
    ∃ m, 0 < m ∧ Segment target L s m ∧
      match firstBad μ w a n with
      | none =>
        read_pc (target.isa.run m s) = ret ∧ Fixed target L (target.isa.run m s) ∧
        RegsRel target (target.isa.run m s) φ ∧
        (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
          read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s) ∧
        (if w then
          MemRel target L (target.isa.run m s) (μ.writeN a (PVM.Num.encodeLE n v.toNat))
        else
          MemRel target L (target.isa.run m s) μ ∧
          read_gpr 64 (X 15) (target.isa.run m s) = BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN a n)))
      | some k => AtExit target L (target.isa.run m s) (excResult i gas φ μ ((a + k) % 2 ^ 32))

/-! ## The per-row obligation -/

/-- **MemTemplateOK**: frozen `TemplateOK` for the rows `Rows`, at assembly level, given
    `LayoutDisjoint L` and the slow path's contract. `hexit` is what `CodeHas` and
    `ExitOutsideCode` give (as in 2a's `alu_template`). -/
def MemTemplateOK (B : Backend) (slowEntry : Layout → Nat → Bool → BitVec 64)
    (Rows : PVM.Instr → Prop) (emit : Ctx → List ArmInst) : Prop :=
  ∀ (L : Layout) P i c, Rows c.ins → CtxFor L (B.panicStub L) P i c →
    LayoutDisjoint L → SlowPathOK L (slowEntry L) →
    (∀ k, k < (emit c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) →
    ∀ s gas φ μ, AsmAt s (L.entryL i) (emit c) → StubsAt target L B s →
      AtPvm target L s i gas true φ μ →
      ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s)

/-- The two rows proposed first. -/
def LoadIndU32Row (ins : PVM.Instr) : Prop := ∃ a b x, ins = .twoRegImm .loadIndU32 a b x
def StoreU16Row (ins : PVM.Instr) : Prop := ∃ a x, ins = .regImm .storeU16 a x

/- What `InstrPost` says for `load_ind_u32 a b x` (via `Spec.Pvm.exec_loadIndU32`,
    `memoryException_range`, `finalState_*`), with A = φ_b + x and q = A mod 2^32:
    * all of q, …, q+3 (mod 2^32) readable: at `entryL (next i)`, φ_a := ℰ⁻¹₄(μ[A..A+4)), μ same;
    * else, with k the first unreadable offset: `AtExit (excResult i gas φ μ ((q + k) % 2^32))`.
    (Documentation only: the theorem's conclusion is `InstrPost` itself.) -/


end Recomp.Arm64.Mem
