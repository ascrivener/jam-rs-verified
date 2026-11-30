import Refines.JamBlock.ImportHelpers
import Refines.JamHistory
import Bridge.JamBlockError
import Bridge.JamBlockState
import Bridge.JamBlockType

/-! # The spine's glue between the stages

- `lifts_bind`: a stage whose result `Lifts` jam-lean's, followed by a continuation whose result
  `Lifts` jam-lean's continuation, `Lifts` the jam-lean bind. Errors propagate unchanged, as both
  sides do.
- `safrole_stateOf`: the Safrole state the spine builds from σ is jam-lean's `σ.safrole`.
- `recent_dagger_spec`: $\beta_H^\dagger$, built from a copy of β_H, is jam-lean's
  `Recent.withParentRoot σ.recent.history H_R`, and its entries keep β_H's map invariants. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Spine

open jam_block Bridge Bridge.JamCollections Bridge.Block

/-- **Composition.** The spine's `match r with | Ok a => k a | Err x => return Err x` is jam-lean's
    `e >>= k'`, through `Lifts`. -/
theorem lifts_bind {α β γ δ I : Type} {f : α → β} {g : γ → δ} (inv : I)
    {r : core.result.Result α import.BlockError} {e : Except JAM.BlockError β} (h : Lifts f r e)
    {k : α → Result (core.result.Result γ import.BlockError × I)} {k' : β → Except JAM.BlockError δ}
    (hk : ∀ a, r = .Ok a → k a ⦃ p => Lifts g p.1 (k' (f a)) ⦄) :
    (match r with
      | .Ok a => k a
      | .Err x => ok (.Err x, inv)) ⦃ p => Lifts g p.1 (e >>= k') ⦄ := by
  cases r with
  | Ok a =>
    simp only [Lifts] at h
    rw [h]
    exact hk a rfl
  | Err x =>
    obtain ⟨y, hy, he⟩ := h
    simp only [WP.spec_ok, Lifts, he]
    exact ⟨y, hy, rfl⟩

/-- `lifts_bind` for a continuation returning a bare result (no `Invoke` state). -/
theorem lifts_bind' {α β γ δ : Type} {f : α → β} {g : γ → δ}
    {r : core.result.Result α import.BlockError} {e : Except JAM.BlockError β} (h : Lifts f r e)
    {k : α → Result (core.result.Result γ import.BlockError)} {k' : β → Except JAM.BlockError δ}
    (hk : ∀ a, r = .Ok a → k a ⦃ p => Lifts g p (k' (f a)) ⦄) :
    (match r with
      | .Ok a => k a
      | .Err x => ok (.Err x)) ⦃ p => Lifts g p (e >>= k') ⦄ := by
  cases r with
  | Ok a =>
    simp only [Lifts] at h
    rw [h]
    exact hk a rfl
  | Err x =>
    obtain ⟨y, hy, he⟩ := h
    simp only [WP.spec_ok, Lifts, he]
    exact ⟨y, hy, rfl⟩

/-- The Safrole state built from σ (with ι copied) is jam-lean's `σ.safrole`. -/
theorem safrole_stateOf (s : state.State) :
    Bridge.JamSafrole.state
      { tau := s.tau, eta := s.eta, prev := s.prev, active := s.active, pending := s.pending,
        staging := s.staging, accumulator := s.accumulator, seal_keys := s.seal_keys,
        ring_root := s.ring_root } = (stateOf s).safrole := rfl

/-- $\beta_H^\dagger$. -/
theorem recent_dagger_spec (s : state.State) (hs : StateInvR s) (h : jam_codec.Header) :
    (do
      let v ← import.clone_recents (alloc.vec.Vec.deref s.recent_history)
      jam_history.with_parent_root v h.prior_state_root) ⦃ out =>
      out.val.map recentBlock =
        JAM.Recent.withParentRoot (stateOf s).recent.history (header h).priorStateRoot.toList ∧
      ∀ y ∈ out.val, MapInv octets32 y.reported ⦄ := by
  have hd : (alloc.vec.Vec.deref s.recent_history).val = s.recent_history.val := by
    unfold alloc.vec.Vec.deref; simp
  step with Refines.JamBlock.Import.clone_recents_spec as ⟨v, hv⟩
  step with Refines.JamHistory.with_parent_root_spec v h.prior_state_root as ⟨out, h1, h2⟩
  rw [hd] at hv
  refine ⟨?_, ?_⟩
  · rw [h1, hv]; rfl
  · intro y hy
    obtain ⟨z, hz, hzr⟩ := h2 y hy
    rw [hzr]
    exact hs.recent z (hv ▸ hz)

end Refines.JamBlock.Spine
