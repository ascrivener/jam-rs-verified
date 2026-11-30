import PVM.Invocation
import Spec.JamPvm.PsiH

/-! # Ψ_M under a context projection (simulation)

Two handlers `f : HostFn H` and `g : HostFn X` that agree on every step through a projection
`π : H → X` of the context, under an invariant `Inv` on `H` (indexed by the gas at the host call)
that `f` preserves at its remaining gas and below, give the same
$\Psi_H^{\ast}$ and $\Psi_M$ results up to `π`. Accumulation uses it with `H` the Rust handler and
`X` jam-lean's `AccCtx`.

No `GasNonIncreasing` is needed: $\Psi_H^{\ast}$'s fuel depends only on the program, the index, the
gas and ϱ̃, not on the handler. Ψ never adds gas (`Spec.Pvm.PsiH.psi_gas_le`), so `Inv` at and below
one call's remaining gas gives `Inv` at the next call's gas. -/

namespace Spec.Pvm

open PVM

variable {H X : Type}

/-- Step agreement of `f` and `g` through `π`, on contexts satisfying `Inv` at the call's gas; the
    result satisfies `Inv` at its remaining gas and below. -/
def StepSim (f : HostFn H) (g : HostFn X) (π : H → X) (Inv : H → Nat → Prop) : Prop :=
  ∀ n gas ω μ h, Inv h gas.toNat →
    (f n gas ω μ h).status = (g n gas ω μ (π h)).status ∧
    (f n gas ω μ h).gas = (g n gas ω μ (π h)).gas ∧
    (f n gas ω μ h).regs = (g n gas ω μ (π h)).regs ∧
    (f n gas ω μ h).mem = (g n gas ω μ (π h)).mem ∧
    π (f n gas ω μ h).ctx = (g n gas ω μ (π h)).ctx ∧
    ∀ g' ≤ (f n gas ω μ h).gas.toNat, Inv (f n gas ω μ h).ctx g'

/-- A $\Psi_H^{\ast}$ result with its context projected. -/
def HostRunResult.mapCtx (π : H → X) (r : HostRunResult H) : HostRunResult X :=
  { status := r.status, pc := r.pc, gas := r.gas, charged := r.charged, regs := r.regs,
    mem := r.mem, ctx := π r.ctx }

theorem psiHFuel_sim (f : HostFn H) (g : HostFn X) (π : H → X) (Inv : H → Nat → Prop)
    (hsim : StepSim f g π Inv) (p : ByteArray) :
    ∀ (fuel i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs) (μ : Memory) (h : H),
      (∀ g' ≤ gas.toNat, Inv h g') →
      (psiHFuel p f fuel i gas ch ω μ h).map (HostRunResult.mapCtx π) =
        psiHFuel p g fuel i gas ch ω μ (π h) ∧
      ∀ r, psiHFuel p f fuel i gas ch ω μ h = some r → ∀ g' ≤ r.gas.toNat, Inv r.ctx g' := by
  intro fuel
  induction fuel with
  | zero => intro i gas ch ω μ h _; simp [psiHFuel]
  | succ n ih =>
    intro i gas ch ω μ h hh
    simp only [psiHFuel]
    have hgle := Spec.Pvm.PsiH.psi_gas_le p i gas ch ω μ
    generalize psi p i gas ch ω μ = r at hgle ⊢
    cases hs : r.status with
    | host hc =>
      simp only []
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsim hc.toNat r.gas r.regs r.mem h (hh _ hgle)
      rw [← e1, ← e2, ← e3, ← e4, ← e5]
      generalize f hc.toNat r.gas r.regs r.mem h = y at e6 ⊢
      cases hy : y.status with
      | cont => exact ih _ _ _ _ _ _ e6
      | panic => exact ⟨rfl, fun r' h' => by cases h'; exact e6⟩
      | oog => exact ⟨rfl, fun r' h' => by cases h'; exact e6⟩
    | _ => exact ⟨rfl, fun r' h' => by
        cases h'; exact fun g' hg' => hh g' (Nat.le_trans hg' hgle)⟩

/-- **Ψ*_H under a projection**: equal up to `π`, and the invariant holds of the final context at
    its remaining gas and below. -/
theorem psiHStar_sim (f : HostFn H) (g : HostFn X) (π : H → X) (Inv : H → Nat → Prop)
    (hsim : StepSim f g π Inv) (p : ByteArray) (i : Nat) (gas : UInt64) (ch : Bool) (ω : Regs)
    (μ : Memory) (h : H) (hh : ∀ g' ≤ gas.toNat, Inv h g') :
    HostRunResult.mapCtx π (psiHStar p i gas ch ω μ f h) = psiHStar p i gas ch ω μ g (π h) ∧
      ∀ g' ≤ (psiHStar p i gas ch ω μ f h).gas.toNat, Inv (psiHStar p i gas ch ω μ f h).ctx g' := by
  unfold psiHStar
  obtain ⟨e, hinv⟩ := psiHFuel_sim f g π Inv hsim p (runMeasure p i gas ch + 1) i gas ch ω μ h hh
  rw [← e]
  cases hr : psiHFuel p f (runMeasure p i gas ch + 1) i gas ch ω μ h with
  | none => exact ⟨rfl, hh⟩
  | some r => exact ⟨rfl, hinv r hr⟩

/-- **`psiM_sim`**: handlers agreeing step by step through `π` under an invariant `Inv` that `f`
    keeps give the same $\Psi_M$ gas used and output, contexts related by `π`, and `Inv` of the
    final context at the remaining gas (the initial gas less the gas used) and below. -/
theorem psiM_sim (f : HostFn H) (g : HostFn X) (π : H → X) (Inv : H → Nat → Prop)
    (hsim : StepSim f g π Inv) (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (h : H)
    (hh : ∀ g' ≤ gas.toNat, Inv h g') :
    (psiM b i gas a f h).1 = (psiM b i gas a g (π h)).1 ∧
    (psiM b i gas a f h).2.1 = (psiM b i gas a g (π h)).2.1 ∧
    π (psiM b i gas a f h).2.2 = (psiM b i gas a g (π h)).2.2 ∧
    ∀ g' ≤ gas.toNat - (psiM b i gas a f h).1, Inv (psiM b i gas a f h).2.2 g' := by
  unfold psiM
  cases standardInit b a with
  | none => exact ⟨rfl, rfl, rfl, fun g' hg' => hh g' (by omega)⟩
  | some t =>
    obtain ⟨p, ω, μ⟩ := t
    simp only []
    obtain ⟨e, hinv⟩ := psiHStar_sim f g π Inv hsim p i gas false ω μ h hh
    unfold psiH
    rw [← e]
    generalize psiHStar p i gas false ω μ f h = r at hinv ⊢
    have hinv' : ∀ g' ≤ gas.toNat - (gas.toNat - r.gas.toNat), Inv r.ctx g' :=
      fun g' hg' => hinv g' (by omega)
    unfold invocationResult HostRunResult.mapCtx
    cases r.status <;> simp only [] <;> (try split) <;>
      first | exact ⟨trivial, trivial, trivial, hinv'⟩ | exact ⟨rfl, rfl, rfl, hinv'⟩

end Spec.Pvm
