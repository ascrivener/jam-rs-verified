import Spec.JamPvm.Exec
import Spec.Recomp.AluBv

/-! # Control rows: which end a block (docs/recomp-control.md)

Target-neutral facts the control templates use about jam-lean, stated once:
`isTerminator_of_ctrl` (ζ_ı ∈ T for every control row except `unlikely` and `ecalli`) and
`isMemRow_ctrl` (control rows touch no memory, so `Spec.Recomp.freeStep_nonmem` applies). -/

namespace Spec.Recomp

open PVM

/-- Whether a control row ends a block: every one except `unlikely` and `ecalli`. -/
def ctrlTerm : Instr → Bool
  | .noArgs .unlikely => false
  | .noArgs _ => true
  | .oneImm _ _ => false
  | _ => true

/-- The control rows (docs/recomp-control.md §1). -/
def isCtrl : Instr → Bool
  | .noArgs _ => true
  | .oneImm _ _ => true
  | .oneOffset _ _ => true
  | .regImm .jumpInd _ _ => true
  | .regImmOffset _ _ _ _ => true
  | .twoRegOffset _ _ _ _ => true
  | .twoRegTwoImm _ _ _ _ _ => true
  | _ => false

/-- The check, per opcode. -/
def ctrlOpcodeOK (n : Nat) : Bool :=
  (match NoArgsOp.ofOpcode? n with
    | some o => isTerminator n == ctrlTerm (.noArgs o) | none => true) &&
  (match OneImmOp.ofOpcode? n with | some _ => !isTerminator n | none => true) &&
  (match OneOffsetOp.ofOpcode? n with | some _ => isTerminator n | none => true) &&
  (match RegImmOp.ofOpcode? n with
    | some .jumpInd => isTerminator n | _ => true) &&
  (match RegImmOffsetOp.ofOpcode? n with | some _ => isTerminator n | none => true) &&
  (match TwoRegOffsetOp.ofOpcode? n with | some _ => isTerminator n | none => true) &&
  (match TwoRegTwoImmOp.ofOpcode? n with | some _ => isTerminator n | none => true)

theorem ctrlOpcodeOK_all : ∀ n, n < 256 → ctrlOpcodeOK n = true := by decide +kernel

theorem zeta_lt256 (P : Program) (i : Nat) : P.zeta i < 256 := by
  unfold Program.zeta
  cases h : P.code[i]? with
  | none => simp
  | some v => simpa using v.toBitVec.isLt

/-- **ζ_ı ∈ T exactly as `ctrlTerm` says**, for every decoded control row. -/
theorem isTerminator_of_ctrl (P : Program) (i : Nat) {ins : Instr}
    (hd : P.decode i = some ins) (hc : isCtrl ins = true) :
    isTerminator (P.zeta i) = ctrlTerm ins := by
  have hk := ctrlOpcodeOK_all (P.zeta i) (zeta_lt256 P i)
  unfold ctrlOpcodeOK at hk
  unfold Program.decode at hd
  dsimp only at hd
  split at hd
  · simp at hd
  all_goals
    simp only [Option.map_eq_some_iff] at hd
    obtain ⟨o, ho, rfl⟩ := hd
    first
    | (simp [isCtrl] at hc; done)
    | (simp only [ho] at hk; cases o <;> simp_all [isCtrl, ctrlTerm])

/-- Control rows touch no memory. -/
theorem isMemRow_ctrl {ins : Instr} (hc : isCtrl ins = true) : Spec.Pvm.isMemRow ins = false := by
  cases ins with
  | regImm o a x => cases o <;> simp_all [isCtrl, Spec.Pvm.isMemRow]
  | _ => simp_all [isCtrl, Spec.Pvm.isMemRow]

/-! ## Branch conditions as 64-bit comparisons -/

/-- §A.5.8's conditions on the registers' bit patterns: `==`, unsigned `<`, signed `<`. -/
def immCondBv : RegImmOffsetOp → BitVec 64 → BitVec 64 → Bool
  | .loadImmJump, _, _ => false
  | .branchEqImm, a, x => a == x
  | .branchNeImm, a, x => !(a == x)
  | .branchLtUImm, a, x => a.ult x
  | .branchLeUImm, a, x => !x.ult a
  | .branchGeUImm, a, x => !a.ult x
  | .branchGtUImm, a, x => x.ult a
  | .branchLtSImm, a, x => a.slt x
  | .branchLeSImm, a, x => !x.slt a
  | .branchGeSImm, a, x => !a.slt x
  | .branchGtSImm, a, x => x.slt a

/-- §A.5.11's conditions on the registers' bit patterns. -/
def regCondBv : TwoRegOffsetOp → BitVec 64 → BitVec 64 → Bool
  | .branchEq, a, b => a == b
  | .branchNe, a, b => !(a == b)
  | .branchLtU, a, b => a.ult b
  | .branchLtS, a, b => a.slt b
  | .branchGeU, a, b => !a.ult b
  | .branchGeS, a, b => !a.slt b

theorem beq_toBitVec (a x : UInt64) : (a.toBitVec == x.toBitVec) = (a.toNat == x.toNat) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]

theorem regImmBranchCond_bv (op : RegImmOffsetOp) (a x : UInt64) :
    Exec.regImmBranchCond op a.toNat x.toNat = immCondBv op a.toBitVec x.toBitVec := by
  rw [Spec.Pvm.regImmBranchCond_eq]
  have e1 := Spec.Pvm.toInt_eq_s64 a; have e2 := Spec.Pvm.toInt_eq_s64 x
  cases op <;> simp only [immCondBv, BitVec.ult, BitVec.slt, ← e1, ← e2, beq_toBitVec] <;>
    first | rfl | (rw [Bool.eq_iff_iff]; simp; all_goals omega)

theorem twoRegBranchCond_bv (op : TwoRegOffsetOp) (a b : UInt64) :
    Exec.twoRegBranchCond op a.toNat b.toNat = regCondBv op a.toBitVec b.toBitVec := by
  rw [Spec.Pvm.twoRegBranchCond_eq]
  have e1 := Spec.Pvm.toInt_eq_s64 a; have e2 := Spec.Pvm.toInt_eq_s64 b
  cases op <;> simp only [regCondBv, BitVec.ult, BitVec.slt, ← e1, ← e2, beq_toBitVec] <;>
    first | rfl | (rw [Bool.eq_iff_iff]; simp; all_goals omega)

/-! ## `branch` from its taken-case resolution -/

/-- When the taken case continues (both b and ı + 1 + skip(ı) start blocks), `branch` goes to b
    or to the next instruction by the condition. -/
theorem branch_of_cont (P : Program) (i : Nat) (y : Int) (cb : Bool)
    (h : (P.branch i y true).1 = .cont) :
    P.branch i y cb = if cb then (.cont, (P.branch i y true).2) else (.cont, P.next i) := by
  simp only [Spec.Pvm.branch_eq] at h ⊢
  split at h
  · simp at h
  · rename_i hn
    simp only [hn, Bool.false_eq_true, ite_false]
    cases cb <;> simp

/-- When the taken case panics, `branch` panics whatever the condition. -/
theorem branch_of_panic (P : Program) (i : Nat) (y : Int) (cb : Bool)
    (h : (P.branch i y true).1 = .panic) : P.branch i y cb = (.panic, i) := by
  rw [Spec.Pvm.branch_eq] at h ⊢
  split at h
  · rename_i hn; rw [if_pos hn]
  · simp at h

end Spec.Recomp
