import PVM.Theorems.HostIds

/-! # Properties of the contexts at which a run calls its host function

`callsOKFuel p f P n i gas ch ω μ x`, by the same recursion as `PVM.psiHFuel`: every context at which
the run calls `f` satisfies `P`. `callsOKM` is the same for `PVM.psiM`. `psiM_ctx_inv_calls`: a
context invariant that every host call keeps *at contexts satisfying `P`* holds of Ψ_M's final context
when the run calls `f` only at such contexts. -/

namespace Spec.Acc

open PVM

def callsOKFuel {X : Type} (p : ByteArray) (f : HostFn X) (P : X → Prop) :
    Nat → Nat → UInt64 → Bool → Regs → Memory → X → Prop
  | 0, _, _, _, _, _, _ => True
  | fuel + 1, i, gas, ch, ω, μ, x =>
    let r := psi p i gas ch ω μ
    match r.status with
    | .host h =>
      P x ∧
        let y := f h.toNat r.gas r.regs r.mem x
        match y.status with
        | .cont => callsOKFuel p f P fuel (blobNext p r.pc) y.gas r.charged y.regs y.mem y.ctx
        | _ => True
    | _ => True

/-- Every context at which Ψ_M's run calls `f` satisfies `P`. -/
def callsOKM {X : Type} (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (f : HostFn X)
    (P : X → Prop) (x : X) : Prop :=
  match standardInit b a with
  | none => True
  | some (p, ω, μ) => callsOKFuel p f P (runMeasure p i gas false + 1) i gas false ω μ x

theorem psiHFuel_ctx_inv_calls {X : Type} (p : ByteArray) (P Q : X → Prop) (f : HostFn X)
    (hf : ∀ h g ω μ x, P x → Q x → Q (f h g ω μ x).ctx) :
    ∀ n i gas ch ω μ x r, Q x → callsOKFuel p f P n i gas ch ω μ x →
      psiHFuel p f n i gas ch ω μ x = some r → Q r.ctx := by
  intro n
  induction n with
  | zero => intros; simp_all [psiHFuel]
  | succ n ih =>
    intro i gas ch ω μ x r hx hc hr
    simp only [psiHFuel] at hr
    simp only [callsOKFuel] at hc
    generalize hres : psi p i gas ch ω μ = res at hr hc
    cases hst : res.status <;> simp only [hst] at hr hc
    case host h =>
      have hy := hf h.toNat res.gas res.regs res.mem x hc.1 hx
      have hc2 := hc.2
      generalize f h.toNat res.gas res.regs res.mem x = y at hr hy hc2
      cases hys : y.status <;> simp only [hys] at hr hc2
      case cont => exact ih _ _ _ _ _ _ _ hy hc2 hr
      all_goals (cases hr; exact hy)
    all_goals (cases hr; exact hx)

/-- **Context invariants for Ψ_M, given the contexts of its host calls.** -/
theorem psiM_ctx_inv_calls {X : Type} (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (x : X)
    (P Q : X → Prop) (f : HostFn X)
    (hf : ∀ h g ω μ x, P x → Q x → Q (f h g ω μ x).ctx) (hx : Q x) (hc : callsOKM b i gas a f P x) :
    Q (psiM b i gas a f x).2.2 := by
  unfold psiM
  unfold callsOKM at hc
  split
  · exact hx
  · rename_i p ω μ hY
    rw [hY] at hc
    dsimp only at hc
    have hq : Q (psiHStar p i gas false ω μ f x).ctx := by
      unfold psiHStar
      cases hr : psiHFuel p f (runMeasure p i gas false + 1) i gas false ω μ x with
      | none => exact hx
      | some r => exact psiHFuel_ctx_inv_calls p P Q f hf _ _ _ _ _ _ _ _ hx hc hr
    unfold invocationResult psiH
    generalize psiHStar p i gas false ω μ f x = r at hq
    dsimp only
    split <;> (try split) <;> exact hq

end Spec.Acc
