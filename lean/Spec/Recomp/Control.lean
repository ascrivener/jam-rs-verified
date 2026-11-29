import Spec.JamPvm.Exec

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

end Spec.Recomp
