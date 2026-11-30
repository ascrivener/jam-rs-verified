import Generated.JamBlock.Funs
import Bridge.JamStatistics
import Spec.BlockStats
import Refines.JamReports.Checks

/-! # jam-block: the state-invariant checks (`crates/jam-block/src/inv.rs`)

`stats_bound_ok` decides `Spec.BlockStats.StatsBound` on the bridged validator statistics. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock

open jam_block Bridge Spec.BlockStats Refines.JamReports

theorem recBound_iff (mt n : Nat) (r : JAM.ValidatorRecord) :
    RecBound mt n r ↔ (r.blocks ≤ n ∧ r.tickets ≤ n * mt ∧ r.preimages ≤ n * 256 ∧
      r.preimagesSize ≤ n * 33554432 ∧ r.guarantees ≤ n ∧ r.assurances ≤ n) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2⟩⟩

@[step] theorem rec_bound_ok_spec (r : jam_statistics.ValidatorRecord) (n mt : U128)
    (hn : n.val ≤ 2 ^ 40) (hmt : mt.val ≤ 2 ^ 40) :
    inv.rec_bound_ok r n mt ⦃ b => (b = true ↔ RecBound mt.val n.val (vrec r)) ⦄ := by
  unfold inv.rec_bound_ok
  rw [recBound_iff]
  simp only [vrec]
  step*
  (simp_all only [UScalar.le_equiv, cast_u128_u64, decide_eq_true_eq, 
    true_and]; try omega)

theorem recs_bound_ok_loop_spec (rs : Slice jam_statistics.ValidatorRecord) (n mt : U128)
    (hn : n.val ≤ 2 ^ 40) (hmt : mt.val ≤ 2 ^ 40) (i : Usize) (hi : i.val ≤ rs.length) :
    inv.recs_bound_ok_loop rs n mt i ⦃ b =>
      (b = true ↔ ∀ r ∈ (rs.val.drop i.val).map vrec, RecBound mt.val n.val r) ⦄ := by
  unfold inv.recs_bound_ok_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨v, hv⟩
    have hd : rs.val.drop i.val = v :: rs.val.drop (i.val + 1) := by
      rw [hv]; exact List.drop_eq_getElem_cons (by scalar_tac)
    step with rec_bound_ok_spec v n mt hn hmt as ⟨b, hb⟩
    rw [hd, List.map_cons]
    by_cases h1 : b = true
    · simp only [h1, ↓reduceIte]
      step as ⟨i2, hi2⟩
      step with recs_bound_ok_loop_spec rs n mt hn hmt i2 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hi2]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨hb.mp h1, h⟩, fun h => h.2⟩
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, List.mem_cons, forall_eq_or_imp,
        false_iff, not_and]
      intro h
      exact absurd (hb.mpr h) (by simp [h1])
  · rename_i hge
    simp only [WP.spec_ok, true_iff]
    have : rs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]
termination_by rs.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem recs_bound_ok_spec (rs : Slice jam_statistics.ValidatorRecord) (n mt : U128)
    (hn : n.val ≤ 2 ^ 40) (hmt : mt.val ≤ 2 ^ 40) :
    inv.recs_bound_ok rs n mt ⦃ b => (b = true ↔ ∀ r ∈ rs.val.map vrec, RecBound mt.val n.val r) ⦄ := by
  unfold inv.recs_bound_ok
  have := recs_bound_ok_loop_spec rs n mt hn hmt 0#usize (by scalar_tac)
  simpa using this

/-- **`stats_bound_ok` decides StatsBound** on the bridged records (`τ % 0 = τ`, as in Lean). -/
theorem stats_bound_ok_spec (vs vl : Slice jam_statistics.ValidatorRecord) (tau E mt : U32) :
    inv.stats_bound_ok vs vl tau E mt ⦃ b => (b = true ↔
      (∀ r ∈ vs.val.map vrec, RecBound mt.val (tau.val % E.val + 1) r) ∧
      (∀ r ∈ vl.val.map vrec, RecBound mt.val (E.val + 1) r)) ⦄ := by
  unfold inv.stats_bound_ok
  have ht := u32_lt tau
  have hE := u32_lt E
  have hm := u32_lt mt
  -- The position in the epoch.
  have hpos : ∀ pos : U32, pos.val = tau.val % E.val →
      (do
        let i ← lift (UScalar.cast .U128 pos)
        let i1 ← i + 1#u128
        let i2 ← lift (UScalar.cast .U128 mt)
        let b ← inv.recs_bound_ok vs i1 i2
        if b then
          let i3 ← lift (UScalar.cast .U128 E)
          let i4 ← i3 + 1#u128
          let i5 ← lift (UScalar.cast .U128 mt)
          inv.recs_bound_ok vl i4 i5
        else ok false) ⦃ b => (b = true ↔
        (∀ r ∈ vs.val.map vrec, RecBound mt.val (tau.val % E.val + 1) r) ∧
        (∀ r ∈ vl.val.map vrec, RecBound mt.val (E.val + 1) r)) ⦄ := by
    intro pos hp
    have hpl : pos.val < 2 ^ 32 := by rw [hp]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi1v : i1.val = tau.val % E.val + 1 := by rw [hi1, hi, cast_u128_u32, hp]
    have hi2v : i2.val = mt.val := by rw [hi2, cast_u128_u32]
    step with recs_bound_ok_spec vs i1 i2 (by omega) (by omega) as ⟨b, hb⟩
    rw [hi1v, hi2v] at hb
    by_cases h1 : b = true
    · simp only [h1, ↓reduceIte]
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi4v : i4.val = E.val + 1 := by rw [hi4, hi3, cast_u128_u32]
      have hi5v : i5.val = mt.val := by rw [hi5, cast_u128_u32]
      step with recs_bound_ok_spec vl i4 i5 (by omega) (by omega) as ⟨b2, hb2⟩
      rw [hi4v, hi5v] at hb2
      rw [hb2]
      exact ⟨fun h => ⟨hb.mp h1, h⟩, fun h => h.2⟩
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff, not_and]
      intro h
      exact absurd (hb.mpr h) (by simp [h1])
  by_cases hE0 : E = 0#u32
  · have h0 : E.val = 0 := by rw [hE0]; rfl
    have := hpos tau (by rw [h0, Nat.mod_zero])
    rw [hE0] at this
    simpa [hE0] using this
  · simp only [hE0, ↓reduceIte]
    have hEv : E.val ≠ 0 := fun h => hE0 (by scalar_tac)
    step as ⟨pos, hpos'⟩
    exact hpos pos hpos'

end Refines.JamBlock
