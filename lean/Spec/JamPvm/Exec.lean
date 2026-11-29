import PVM.Machine
import Spec.JamPvm.Control
import Spec.JamPvm.ExecMem

/-! # Characterisation of jam-lean's regular execution on the non-memory rows (GP v0.8.1 §A.5)

The refinement proof of `Refines/JamPvm/Exec.lean` uses jam-lean's `Program.exec` on the rows
that leave memory unchanged only through these lemmas, one per row family. Each states the
`Mutation` in full: memory unchanged and `reads = writes = []`. -/

namespace Spec.Pvm

open PVM Num Exec

variable (P : Program) (i : Nat) (ω : Regs) (μ : Memory)

/-- $\varepsilon^\mu = \blacktriangleright$ when nothing is read or written (GP eq. (A.9)). -/
theorem memoryException_nil : memoryException μ [] [] = none := rfl

/-- §A.5.1 `trap`. -/
theorem exec_trap : P.exec i (.noArgs .trap) ω μ =
    { status := .panic, pc := P.next i, regs := ω, mem := μ } := rfl

/-- §A.5.1 `fallthrough`. -/
theorem exec_fallthrough : P.exec i (.noArgs .fallthrough) ω μ =
    { status := (P.sjump i (P.next i)).1, pc := (P.sjump i (P.next i)).2, regs := ω, mem := μ } := rfl

/-- §A.5.1 `unlikely`. -/
theorem exec_unlikely : P.exec i (.noArgs .unlikely) ω μ =
    { status := .cont, pc := P.next i, regs := ω, mem := μ } := rfl

/-- §A.5.2 `ecalli`. -/
theorem exec_ecalli (x : UInt64) : P.exec i (.oneImm .ecalli x) ω μ =
    { status := .host x, pc := P.next i, regs := ω, mem := μ } := rfl

/-- §A.5.3 `load_imm_64`. -/
theorem exec_loadImm64 (a : RegIdx) (x : UInt64) : P.exec i (.regExtImm .loadImm64 a x) ω μ =
    { status := .cont, pc := P.next i, regs := ω.set a (UInt64.ofNat x.toNat), mem := μ } := rfl

/-- §A.5.5 `jump`. -/
theorem exec_jump (x : Int) : P.exec i (.oneOffset .jump x) ω μ =
    { status := (P.sjump i x).1, pc := (P.sjump i x).2, regs := ω, mem := μ } := rfl

/-- §A.5.6 `jump_ind`. -/
theorem exec_jumpInd (a : RegIdx) (x : UInt64) : P.exec i (.regImm .jumpInd a x) ω μ =
    { status := (P.djump i (((ω.get a).toNat + x.toNat) % 2 ^ 32)).1,
      pc := (P.djump i (((ω.get a).toNat + x.toNat) % 2 ^ 32)).2, regs := ω, mem := μ } := rfl

/-- §A.5.6 `load_imm`. -/
theorem exec_loadImm (a : RegIdx) (x : UInt64) : P.exec i (.regImm .loadImm a x) ω μ =
    { status := .cont, pc := P.next i, regs := ω.set a (UInt64.ofNat x.toNat), mem := μ } := rfl

/-- §A.5.8 `load_imm_jump`. -/
theorem exec_loadImmJump (a : RegIdx) (x : UInt64) (y : Int) :
    P.exec i (.regImmOffset .loadImmJump a x y) ω μ =
    { status := (P.sjump i y).1, pc := (P.sjump i y).2, regs := ω.set a (UInt64.ofNat x.toNat),
      mem := μ } := rfl

/-- §A.5.8 `branch_*_imm`. -/
theorem exec_branchImm (op : RegImmOffsetOp) (h : op ≠ .loadImmJump) (a : RegIdx) (x : UInt64)
    (y : Int) : P.exec i (.regImmOffset op a x y) ω μ =
    { status := (P.branch i y (regImmBranchCond op (ω.get a).toNat x.toNat)).1,
      pc := (P.branch i y (regImmBranchCond op (ω.get a).toNat x.toNat)).2, regs := ω, mem := μ } := by
  cases op <;> first | exact absurd rfl h | rfl

/-- §A.5.9. -/
theorem exec_twoReg (op : TwoRegOp) (d a : RegIdx) : P.exec i (.twoReg op d a) ω μ =
    { status := .cont, pc := P.next i, regs := ω.set d (UInt64.ofNat (twoRegAlu op (ω.get a).toNat)),
      mem := μ } := rfl

/-- §A.5.10, the ALU rows: those where `twoRegImmAlu` is defined. -/
theorem exec_twoRegImm (op : TwoRegImmOp) (a b : RegIdx) (x : UInt64) (v : Nat)
    (h : twoRegImmAlu op (ω.get a).toNat (ω.get b).toNat x.toNat = some v) :
    P.exec i (.twoRegImm op a b x) ω μ =
    { status := .cont, pc := P.next i, regs := ω.set a (UInt64.ofNat v), mem := μ } := by
  cases op <;> simp_all [Program.exec, twoRegImmAlu]

/-- §A.5.11. -/
theorem exec_twoRegOffset (op : TwoRegOffsetOp) (a b : RegIdx) (x : Int) :
    P.exec i (.twoRegOffset op a b x) ω μ =
    { status := (P.branch i x (twoRegBranchCond op (ω.get a).toNat (ω.get b).toNat)).1,
      pc := (P.branch i x (twoRegBranchCond op (ω.get a).toNat (ω.get b).toNat)).2, regs := ω,
      mem := μ } := rfl

/-- §A.5.12 `load_imm_jump_ind`: the address reads $\varphi_B$ before $\varphi_A$ is set. -/
theorem exec_loadImmJumpInd (a b : RegIdx) (x y : UInt64) :
    P.exec i (.twoRegTwoImm .loadImmJumpInd a b x y) ω μ =
    { status := (P.djump i (((ω.get b).toNat + y.toNat) % 2 ^ 32)).1,
      pc := (P.djump i (((ω.get b).toNat + y.toNat) % 2 ^ 32)).2,
      regs := ω.set a (UInt64.ofNat x.toNat), mem := μ } := rfl

/-- §A.5.13. -/
theorem exec_threeReg (op : ThreeRegOp) (a b d : RegIdx) : P.exec i (.threeReg op a b d) ω μ =
    { status := .cont, pc := P.next i,
      regs := ω.set d (UInt64.ofNat (threeRegAlu op (ω.get a).toNat (ω.get b).toNat (ω.get d).toNat)),
      mem := μ } := rfl

/-- The branch conditions of §A.5.8, row by row. -/
theorem regImmBranchCond_eq (op : RegImmOffsetOp) (a x : Nat) : regImmBranchCond op a x =
    match op with
    | .loadImmJump => false
    | .branchEqImm => a == x
    | .branchNeImm => a != x
    | .branchLtUImm => decide (a < x)
    | .branchLeUImm => decide (a ≤ x)
    | .branchGeUImm => decide (a ≥ x)
    | .branchGtUImm => decide (a > x)
    | .branchLtSImm => decide (s64 a < s64 x)
    | .branchLeSImm => decide (s64 a ≤ s64 x)
    | .branchGeSImm => decide (s64 a ≥ s64 x)
    | .branchGtSImm => decide (s64 a > s64 x) := by
  cases op <;> simp [regImmBranchCond]

/-- The branch conditions of §A.5.11, row by row. -/
theorem twoRegBranchCond_eq (op : TwoRegOffsetOp) (a b : Nat) : twoRegBranchCond op a b =
    match op with
    | .branchEq => a == b
    | .branchNe => a != b
    | .branchLtU => decide (a < b)
    | .branchLtS => decide (s64 a < s64 b)
    | .branchGeU => decide (a ≥ b)
    | .branchGeS => decide (s64 a ≥ s64 b) := by
  cases op <;> simp [twoRegBranchCond]

/-- E2: a non-memory row leaves memory unchanged and reads and writes nothing. -/
theorem exec_nonmem_frame (ins : Instr) (hm : isMemRow ins = false) :
    (P.exec i ins ω μ).mem = μ ∧ (P.exec i ins ω μ).reads = [] ∧ (P.exec i ins ω μ).writes = [] := by
  cases ins with
  | noArgs o => cases o <;> simp [Program.exec]
  | oneImm o x => cases o; simp [Program.exec]
  | regExtImm o a x => cases o; simp [Program.exec]
  | twoImm => simp [isMemRow] at hm
  | oneOffset o x => cases o; simp [Program.exec]
  | regImm o a x => cases o <;> simp_all [isMemRow, Program.exec]
  | regTwoImm => simp [isMemRow] at hm
  | regImmOffset o a x y => cases o <;> simp [Program.exec]
  | twoReg o d a => simp [Program.exec]
  | twoRegImm o a b x => cases o <;> simp_all [isMemRow, Program.exec]
  | twoRegOffset o a b x => simp [Program.exec]
  | twoRegTwoImm o a b x y => cases o; simp [Program.exec]
  | threeReg o a b d => simp [Program.exec]

/-- On the ALU rows of §A.5.10, `twoRegImmAlu` is defined. -/
theorem twoRegImmAlu_isSome (op : TwoRegImmOp) (a b : RegIdx) (x : UInt64) (u v w : Nat)
    (hm : isMemRow (.twoRegImm op a b x) = false) : (twoRegImmAlu op u v w).isSome := by
  cases op <;> simp_all [isMemRow, twoRegImmAlu]

/-! ## $\Psi_1$ -/

/-- $\Psi_1$ (GP eqs. (A.7)–(A.10)), as jam-lean defines it. -/
theorem step_eq (gas : UInt64) (charged : Bool) : P.step i gas charged ω μ =
    { status := (Program.finalState (P.chargeGas i gas charged).1 i ω μ
          (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ)
          (memoryException μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).reads
            (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).writes)).1,
      pc := (Program.finalState (P.chargeGas i gas charged).1 i ω μ
          (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ)
          (memoryException μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).reads
            (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).writes)).2.1,
      gas := (P.chargeGas i gas charged).2.1,
      regs := (Program.finalState (P.chargeGas i gas charged).1 i ω μ
          (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ)
          (memoryException μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).reads
            (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).writes)).2.2.1,
      mem := (Program.finalState (P.chargeGas i gas charged).1 i ω μ
          (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ)
          (memoryException μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).reads
            (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).writes)).2.2.2,
      charged := (P.chargeGas i gas charged).2.2 &&
        !(isTerminator (P.zeta i) && Program.Status.continuesOrHost
          (Program.finalState (P.chargeGas i gas charged).1 i ω μ
            (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ)
            (memoryException μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).reads
              (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).writes)).1) } := by
  simp only [Program.step, Bool.not_or, Bool.not_not]

/-- When gas charging does not continue, $\Psi_1$ stops at $\imath$ with $\varphi$, $\mu$ unchanged. -/
theorem finalState_ne (εg : Status) (h : εg ≠ .cont) (m : Mutation) (e : Option (Option Nat)) :
    Program.finalState εg i ω μ m e = (εg, i, ω, μ) := by
  simp [Program.finalState, h]

/-- $\varepsilon \in \{\blacktriangleright\} \cup \{\hbar\} \times \mathbb{N}_R$. -/
theorem continuesOrHost_eq (s : Status) : Program.Status.continuesOrHost s =
    match s with
    | .cont => true
    | .host _ => true
    | _ => false := by
  cases s <;> rfl

end Spec.Pvm
