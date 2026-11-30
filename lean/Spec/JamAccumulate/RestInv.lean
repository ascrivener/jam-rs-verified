import Spec.JamAccumulate.Rest

/-! # Invariants of `query`, `solicit` and `forget` (accumulation PR6)

Each keeps $x_s$ an account and moves no balance. Stated about jam-lean's functions so the
refinement proofs never unfold them. -/

namespace Spec.Acc

open JAM PVM AccHost

theorem requestLenBound_eq : ServiceAccount.requestLenBound = 2 ^ 32 - 2 := rfl

/-- `requestSet` changes only the dictionary and the footprint. -/
theorem requestSet_fields (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    (a.requestSet h z t).balance = a.balance ∧ (a.requestSet h z t).supervisorBalance = a.supervisorBalance ∧
      (a.requestSet h z t).gratis = a.gratis ∧
      (a.requestSet h z t).items = (if (a.requestGet h z).isSome then a.items else a.items + 2) ∧
      (a.requestSet h z t).octets = (if (a.requestGet h z).isSome then a.octets else a.octets + (81 + z)) := by
  unfold ServiceAccount.requestSet
  cases a.requestGet h z <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `requestErase` changes only the dictionary and the footprint. -/
theorem requestErase_fields (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    (a.requestErase h z).balance = a.balance ∧ (a.requestErase h z).supervisorBalance = a.supervisorBalance := by
  unfold ServiceAccount.requestErase
  cases a.requestGet h z <;> exact ⟨rfl, rfl⟩

/-- Putting an account of the same weight at an existing id keeps $x_s$ and the total. -/
theorem putAcct_keeps (X : Implications) (D : Nat) (a a' : ServiceAccount)
    (hD : X.state.accounts.get? D = some a) (hw : weight a' = weight a)
    (hs : (X.state.accounts.get? X.id).isSome) : KeepsX X (putAcct X D a') := by
  refine ⟨rfl, ?_, ?_⟩
  · show ((putAcct X D a').state.accounts.get? X.id).isSome
    rw [putAcct_get]; split <;> simp_all
  · have := putAcct_total X D a' a hD
    omega

theorem requestSet_weight (a : ServiceAccount) (h : List UInt8) (z : Nat) (t : List Nat) :
    weight (a.requestSet h z t) = weight a := by
  have := requestSet_fields a h z t
  unfold weight; rw [this.1, this.2.1]

theorem requestErase_weight (a : ServiceAccount) (h : List UInt8) (z : Nat) :
    weight (a.requestErase h z) = weight a := by
  have := requestErase_fields a h z
  unfold weight; rw [this.1, this.2]

theorem forgetAccount_weight (a a' : ServiceAccount) (h : List UInt8) (z slot period : Nat)
    (hf : forgetAccount a h z slot period = some a') : weight a' = weight a := by
  unfold forgetAccount at hf
  split at hf
  · cases hf; exact requestErase_weight a h z
  · dsimp only at hf
    split at hf
    · cases hf; exact requestErase_weight a h z
    · cases hf
  · cases hf; exact requestSet_weight a h z _
  · dsimp only at hf
    split at hf
    · cases hf; exact requestSet_weight a h z _
    · cases hf
  · cases hf

theorem query_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (query gas ω μ c).ctx.1 := by
  rw [query_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · cases readMem μ (reg ω 8) 32 with
      | none => exact keepsX_refl _ hs
      | some h =>
        dsimp only
        cases namedAccount c.1.self c.1.state.accounts (reg ω 7) with
        | none => exact keepsX_refl _ hs
        | some _ => exact keepsX_refl _ hs

theorem solicit_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (solicit env gas ω μ c).ctx.1 := by
  rw [solicit_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · cases readMem μ (reg ω 8) 32 with
      | none => exact keepsX_refl _ hs
      | some h =>
        dsimp only
        unfold solicitStep
        cases hD : c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
        | none => exact keepsX_refl _ hs
        | some a =>
          dsimp only
          cases solicitHistory (a.requestGet h (reg ω 9)) env.slot with
          | none => exact keepsX_refl _ hs
          | some t =>
            dsimp only
            split
            · exact keepsX_refl _ hs
            · split
              · exact keepsX_refl _ hs
              · exact putAcct_keeps _ _ a _ hD (requestSet_weight a h _ t) hs

theorem forget_keeps (env : AccEnv) (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (forget env gas ω μ c).ctx.1 := by
  rw [forget_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · cases readMem μ (reg ω 8) 32 with
      | none => exact keepsX_refl _ hs
      | some h =>
        dsimp only
        unfold forgetStep
        cases hD : c.1.state.accounts.get? (tgt (reg ω 7) c.1.id) with
        | none => exact keepsX_refl _ hs
        | some a =>
          dsimp only
          cases hf : forgetAccount a h (reg ω 9) env.slot env.params.expungePeriod with
          | none => exact keepsX_refl _ hs
          | some a' =>
            dsimp only
            split
            · exact keepsX_refl _ hs
            · exact putAcct_keeps _ _ a a' hD (forgetAccount_weight a a' h _ _ _ hf) hs

end Spec.Acc
