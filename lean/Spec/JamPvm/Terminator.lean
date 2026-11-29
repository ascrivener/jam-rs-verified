import PVM.Blob

/-! # The block-termination opcodes $T$ (GP v0.8.1 §A.3)

The paper's set $T$ as a list, and the lemma that jam-lean's `isTerminator` reads it, for every
octet. -/

namespace Spec.Pvm

open PVM

/-- $T$: `trap`, `fallthrough`, `jump`, `jump_ind`, `load_imm_jump`, the `branch_*_imm`, the
    `branch_*` and `load_imm_jump_ind` (GP §A.3). -/
def terminatorTable : List Nat :=
  [0, 1, 40, 50, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 170, 171, 172, 173, 174, 175, 180]

/-- `isTerminator` reads `terminatorTable`. -/
theorem isTerminator_eq (n : Nat) (h : n < 256) : isTerminator n = terminatorTable.contains n := by
  revert n; decide +kernel

end Spec.Pvm
