import PVM.Machine

/-! # Characterisation of jam-lean's gas stage of $\Psi_1$ (GP v0.8.1 §A.4, eq. (A.8))

`Refines/JamPvm/GasCharge.lean` uses only this lemma, never jam-lean's definition directly. -/

namespace Spec.Pvm.GasCharge

open PVM

theorem chargeGas_eq (P : Program) (i : Nat) (gas : UInt64) (charged : Bool) :
    P.chargeGas i gas charged =
      if charged then (.cont, gas, true)
      else if gas.toNat ≥ P.blockCost (P.blockStartOf i) then
        (.cont, UInt64.ofNat (gas.toNat - P.blockCost (P.blockStartOf i)), true)
      else (.oog, gas, false) := rfl

end Spec.Pvm.GasCharge
