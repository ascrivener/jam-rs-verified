import Refines.JamPvm.GasSim
import Refines.JamPvm.Control
import Bridge.JamPvm.Exec
import Spec.JamPvm.GasCharge

/-! # The Rust gas stage of $\Psi_1$ refines jam-lean's (GP v0.8.1 §A.4, eq. (A.8))

`crates/jam-pvm/src/gas_charge.rs` against jam-lean's `PVM.Program.chargeGas`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-- The gas stage of $\Psi_1$: `charge_gas prog i gas charged` returns without panicking (no
    underflow) and its status, gas and charged flag are jam-lean's `Program.chargeGas`, with
    `P := programOf prog`, when the code is shorter than `usize::MAX - 25` (`hc`) and
    `256 · (|c| + 2)` fits a `usize` (`hlen`); both are discharged at Ψ. -/
theorem charge_gas_spec (prog : program.Program) (i : Usize) (gas : U64) (charged : Bool)
    (hc : prog.code.length + 25 ≤ Usize.max) (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) :
    gas_charge.charge_gas prog i gas charged ⦃ r =>
      statusOf r.1 = ((programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged).1 ∧
      r.2.1.val = ((programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged).2.1.toNat ∧
      r.2.2 = ((programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged).2.2 ⦄ := by
  unfold gas_charge.charge_gas
  rw [Spec.Pvm.GasCharge.chargeGas_eq]
  have hg : (UInt64.ofNat gas.val).toNat = gas.val := by
    have := gas.hBounds; simp
  cases charged
  · simp only [Bool.false_eq_true, if_false]
    step with block_start_of_spec prog i hc
    step with Refines.JamPvm.Gas.block_cost_spec prog i1 hlen
    rw [hg, ← i1_post, ← cost_post]
    split
    · rename_i h
      have h' : cost.val ≤ gas.val := h
      rw [if_pos h']
      step*
      simp only [statusOf, true_and]
      have := gas.hBounds
      rw [i2_post, UInt64.toNat_ofNat']
      have : gas.val < 2 ^ 64 := by scalar_tac
      omega
    · rename_i h
      have h' : ¬ gas.val ≥ cost.val := fun e => h e
      rw [if_neg h']
      simp [statusOf, hg]
  · simp [statusOf, hg]

end Refines.JamPvm
