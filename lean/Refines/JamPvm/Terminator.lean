import Generated.JamPvm.Funs
import Bridge.JamPvm.Program
import Spec.JamPvm.Terminator

/-! # `is_terminator` refines jam-lean's `isTerminator` (GP v0.8.1 §A.3) -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-- $T$: `is_terminator op` is `PVM.isTerminator op`, for every octet. -/
theorem is_terminator_spec (b : U8) :
    terminator.is_terminator b ⦃ r => r = PVM.isTerminator b.val ⦄ := by
  have key : ∀ n : Fin 256, okIs (terminator.is_terminator ⟨BitVec.ofNat 8 n⟩)
      (fun r => decide (r = Spec.Pvm.terminatorTable.contains n.val)) = true := by
    decide +kernel
  rw [Spec.Pvm.isTerminator_eq _ b.hBounds, ← u8_ofNat_val b]
  have := okIs_spec (key ⟨b.val, b.hBounds⟩)
  simpa using this

end Refines.JamPvm
