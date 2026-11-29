import Spec.JamPvm.Exec
import Spec.JamPvm.GasCharge
import PVM.Logic.Free

/-! # Ψ₁ split into its gas stage and the gas-free step (docs/recompiler-core.md §6.2, items 1–2)

The recompiler's core proof (`Recomp/Core/Simulation.lean`) uses jam-lean's Ψ₁ only through these
lemmas, `Spec.Pvm.psi_eq`, `Spec.Pvm.step_measure_lt` and `Spec.Pvm.GasCharge.chargeGas_eq`. -/

namespace Spec.Recomp

open PVM

variable (P : Program) (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory)

/-- The gas-free step, as `finalState .cont` of the decoded row. -/
theorem freeStep_eq : P.freeStep i ω μ =
    Program.finalState .cont i ω μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ)
      (memoryException μ (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).reads
        (P.exec i ((P.decode i).getD (.noArgs .trap)) ω μ).writes) := rfl

/-- The gas-free step of a row that touches no memory (`isMemRow = false`) is its regular
    execution: ε^μ = ▸ because 𝐫 = 𝐰 = [] (`Spec.Pvm.exec_nonmem_frame`). -/
theorem freeStep_nonmem {ins : Instr} (hd : P.decode i = some ins)
    (hm : Spec.Pvm.isMemRow ins = false) :
    P.freeStep i ω μ = ((P.exec i ins ω μ).status, (P.exec i ins ω μ).pc,
      (P.exec i ins ω μ).regs, (P.exec i ins ω μ).mem) := by
  obtain ⟨-, hr, hw⟩ := Spec.Pvm.exec_nonmem_frame P i ω μ ins hm
  rw [freeStep_eq, hd, Option.getD_some, hr, hw, Spec.Pvm.memoryException_nil,
    Spec.Pvm.finalState_none]

/-- When the gas stage continues, the charged flag it returns is ⊤. -/
theorem chargeGas_charged_of_cont (h : (P.chargeGas i gas ch).1 = .cont) :
    (P.chargeGas i gas ch).2.2 = true := by
  rw [Spec.Pvm.GasCharge.chargeGas_eq] at h ⊢
  split <;> [rfl; (split <;> [rfl; simp_all])]

/-- When the gas stage does not continue, it is (∞, ϱ, ⊥) from ϱ̃ = ⊥. -/
theorem chargeGas_of_ne_cont (h : (P.chargeGas i gas ch).1 ≠ .cont) :
    ch = false ∧ P.chargeGas i gas ch = (.oog, gas, false) := by
  rw [Spec.Pvm.GasCharge.chargeGas_eq] at h ⊢
  cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · split <;> simp_all
  · exact absurd rfl h

/-- **Ψ₁ after a continuing gas stage** is the gas-free step, with the charged gas and
    ϱ̃* = ¬(ζ_ı ∈ T ∧ ε* ∈ {▸} ∪ {ħ} × ℕ_R) (GP eqs. (A.7)–(A.10)). -/
theorem step_of_cont (h : (P.chargeGas i gas ch).1 = .cont) :
    P.step i gas ch ω μ =
      { status := (P.freeStep i ω μ).1, pc := (P.freeStep i ω μ).2.1,
        gas := (P.chargeGas i gas ch).2.1,
        charged := !(isTerminator (P.zeta i) &&
          Program.Status.continuesOrHost (P.freeStep i ω μ).1),
        regs := (P.freeStep i ω μ).2.2.1, mem := (P.freeStep i ω μ).2.2.2 } := by
  have hc := chargeGas_charged_of_cont P i gas ch h
  simp only [Program.step, Program.freeStep, h, hc]
  simp

/-- **Ψ₁ when the gas stage fails**: ∞ at ı, gas, registers and memory unchanged, ϱ̃ = ⊥. -/
theorem step_of_ne_cont (h : (P.chargeGas i gas ch).1 ≠ .cont) :
    P.step i gas ch ω μ =
      { status := .oog, pc := i, gas := gas, charged := false, regs := ω, mem := μ } := by
  obtain ⟨-, hg⟩ := chargeGas_of_ne_cont P i gas ch h
  simp only [Program.step, hg, Program.finalState]
  simp

end Spec.Recomp
