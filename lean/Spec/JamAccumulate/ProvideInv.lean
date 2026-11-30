import Spec.JamAccumulate.Rest

/-! # `provide` keeps the accounts (GP v0.8.1 Appendix B, Ω_♈)

`provide` changes only the provisions: the service id and the accounts are those it started with,
so $x_s$ stays an account and the total balance is unchanged. -/

namespace Spec.Acc

open JAM PVM AccHost

theorem provideStep_keeps (X : Implications) (S : Nat) (i : List UInt8) (z : Nat)
    (hs : (X.state.accounts.get? X.id).isSome) : KeepsX X (provideStep X S i z).2 := by
  unfold provideStep
  split
  · exact keepsX_refl _ hs
  · split
    · exact keepsX_refl _ hs
    · split
      · exact keepsX_refl _ hs
      · exact ⟨rfl, hs, Nat.le_refl _⟩

theorem provide_keeps (gas : Nat) (ω : Regs) (μ : Memory) (c : AccCtx)
    (hs : (c.1.state.accounts.get? c.1.id).isSome) : KeepsX c.1 (provide gas ω μ c).ctx.1 := by
  rw [provide_eq]; unfold charged
  split
  · exact keepsX_refl _ hs
  · dsimp only
    split
    · exact keepsX_refl _ hs
    · cases readMem μ (reg ω 8) (reg ω 9) with
      | none => exact keepsX_refl _ hs
      | some i => exact provideStep_keeps c.1 _ i _ hs

end Spec.Acc
