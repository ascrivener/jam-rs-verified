import Generated.JamDisputes.Funs
import Bridge.JamDisputes
import Bridge.EdVerify
import Bridge.Hash
import Refines.JamAssurances
import Refines.JamCollections
import Spec.Disputes

/-! # Disputes (`crates/jam-disputes`): helpers, the signed messages, one verdict's checks -/

open Aeneas Aeneas.Std Result

namespace Refines.JamDisputes

open jam_disputes Bridge Bridge.JamCollections Refines.JamCollections Refines.JamCodec

theorem key_cmp_spec (a b : Std.Array U8 32#usize) :
    jam_collections.ArrayU832.Insts.Jam_collectionsKey.key_cmp a b ⦃ o =>
      o = compare (hashList a) (hashList b) ⦄ := by
  rw [Disputes.hashList_eq_octets32]; exact octets32_keyRefines a b

@[step] theorem hash_lt_spec (a b : Std.Array U8 32#usize) :
    hash_lt a b ⦃ r => r = decide (hashList a < hashList b) ⦄ := by
  unfold hash_lt
  step with key_cmp_spec a b as ⟨o, ho⟩
  have h := (Std.compare_eq_lt (a := hashList a) (b := hashList b))
  rcases o <;> simp only [WP.spec_ok] <;> rw [← ho] at h
  · exact (decide_eq_true (h.mp rfl)).symm
  · exact (decide_eq_false (fun hl => by have := h.mpr hl; simp at this)).symm
  · exact (decide_eq_false (fun hl => by have := h.mpr hl; simp at this)).symm

@[step] theorem hash_eq_spec (a b : Std.Array U8 32#usize) :
    jam_disputes.hash_eq a b ⦃ r => r = (hashList a == hashList b) ⦄ := by
  unfold jam_disputes.hash_eq
  step with key_cmp_spec a b as ⟨o, ho⟩
  have h := (Std.compare_eq_iff_eq (a := hashList a) (b := hashList b))
  rcases o <;> simp only [WP.spec_ok] <;> rw [← ho] at h
  · exact (beq_eq_false_iff_ne.mpr (fun he => by have := h.mpr he; simp at this)).symm
  · exact (beq_iff_eq.mpr (h.mp rfl)).symm
  · exact (beq_eq_false_iff_ne.mpr (fun he => by have := h.mpr he; simp at this)).symm

theorem in_slice_loop_spec (s : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize)
    (i : Usize) (hi : i.val ≤ s.length) :
    in_slice_loop s h i ⦃ r => r = ((s.val.drop i.val).map hashList).contains (hashList h) ⦄ := by
  unfold in_slice_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    have hd : s.val.drop i.val = a :: s.val.drop (i.val + 1) := by
      rw [ha]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd]
    step as ⟨b, hb⟩
    split
    · rename_i hbt
      have : (hashList h == hashList a) = true := by rw [BEq.comm, ← hb, hbt]
      simp only [WP.spec_ok, List.map_cons, List.contains_cons, this, Bool.true_or]
    · rename_i hbt
      step as ⟨i2, hi2⟩
      step with in_slice_loop_spec s h i2 (by scalar_tac) as ⟨r, hr⟩
      simp only [List.map_cons, List.contains_cons]
      rw [hr, hi2]
      have : (hashList h == hashList a) = false := by
        rw [BEq.comm]; simpa [hb] using hbt
      rw [this, Bool.false_or]
  · rename_i hge
    have : s.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem in_slice_spec (s : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize) :
    in_slice s h ⦃ r => r = (s.val.map hashList).contains (hashList h) ⦄ := by
  unfold in_slice
  step with in_slice_loop_spec s h 0#usize (by simp) as ⟨r, hr⟩
  simpa using hr

theorem drop_pred_cons {α : Type} (l : List α) (i : Nat) (h1 : 1 ≤ i) (h2 : i < l.length) :
    l.drop (i - 1) = l[i - 1] :: l[i] :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by omega)]
  have : i - 1 + 1 = i := by omega
  rw [this, List.drop_eq_getElem_cons h2]

theorem drop_pred_short {α : Type} (l : List α) (i : Nat) (h : l.length ≤ i) :
    (l.drop (i - 1)).length ≤ 1 := by
  rw [List.length_drop]; omega

theorem votes_ordered_loop_spec (votes : Slice jam_codec.Judgment) (i : Usize) (h1 : 1 ≤ i.val)
    (h2 : i.val ≤ votes.length + 1) :
    votes_ordered_loop votes i ⦃ r =>
      r = JAM.orderedUniqByNat (·.index) ((votes.val.drop (i.val - 1)).map judgment) ⦄ := by
  unfold votes_ordered_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < votes.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    rw [drop_pred_cons _ _ h1 hlt', List.map_cons, List.map_cons, Spec.Disputes.orderedUniqByNat_cons_cons]
    have hj' : votes.val[i.val - 1] = j := by rw [hj]; congr 1; scalar_tac
    have hj1' : votes.val[i.val] = j1 := by rw [hj1]
    rw [hj', hj1']
    split
    · rename_i hge
      have : decide ((judgment j).index < (judgment j1).index) = false :=
        decide_eq_false (by simp only [judgment]; scalar_tac)
      simp [this]
    · rename_i hge
      have : decide ((judgment j).index < (judgment j1).index) = true :=
        decide_eq_true (by simp only [judgment]; scalar_tac)
      step as ⟨i3, hi3⟩
      step with votes_ordered_loop_spec votes i3 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, this, Bool.true_and]
      have hi3' : i3.val - 1 = i.val := by scalar_tac
      rw [hi3', List.drop_eq_getElem_cons hlt', hj1', List.map_cons]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [Spec.Disputes.orderedUniqByNat_short]
    rw [List.length_map]; exact drop_pred_short _ _ (by scalar_tac)
termination_by votes.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem votes_ordered_spec (votes : Slice jam_codec.Judgment) :
    votes_ordered votes ⦃ r => r = JAM.orderedUniqByNat (·.index) (votes.val.map judgment) ⦄ := by
  unfold votes_ordered
  step with votes_ordered_loop_spec votes 1#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem verdicts_ordered_loop_spec (vs : Slice jam_codec.Verdict) (i : Usize) (h1 : 1 ≤ i.val)
    (h2 : i.val ≤ vs.length + 1) :
    verdicts_ordered_loop vs i ⦃ r =>
      r = JAM.orderedUniqBy (·.target.toList) ((vs.val.drop (i.val - 1)).map verdict) ⦄ := by
  unfold verdicts_ordered_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < vs.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    rw [drop_pred_cons _ _ h1 hlt', List.map_cons, List.map_cons, Spec.Disputes.orderedUniqBy_cons_cons]
    have hj' : vs.val[i.val - 1] = j := by rw [hj]; congr 1; scalar_tac
    have hj1' : vs.val[i.val] = j1 := by rw [hj1]
    rw [hj', hj1']
    step as ⟨b, hb⟩
    have hk : ∀ w : jam_codec.Verdict, (verdict w).target.toList = hashList w.target := fun _ => rfl
    rw [hk, hk, ← hb]
    split
    · rename_i hbt
      step as ⟨i3, hi3⟩
      step with verdicts_ordered_loop_spec vs i3 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hbt, Bool.true_and]
      have hi3' : i3.val - 1 = i.val := by scalar_tac
      rw [hi3', List.drop_eq_getElem_cons hlt', hj1', List.map_cons]
    · rename_i hbt
      simp only [WP.spec_ok]
      simp at hbt; simp [hbt]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [Spec.Disputes.orderedUniqBy_short]
    rw [List.length_map]; exact drop_pred_short _ _ (by scalar_tac)
termination_by vs.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem verdicts_ordered_spec (vs : Slice jam_codec.Verdict) :
    verdicts_ordered vs ⦃ r => r = JAM.orderedUniqBy (·.target.toList) (vs.val.map verdict) ⦄ := by
  unfold verdicts_ordered
  step with verdicts_ordered_loop_spec vs 1#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem culprits_ordered_loop_spec (vs : Slice jam_codec.Culprit) (i : Usize) (h1 : 1 ≤ i.val)
    (h2 : i.val ≤ vs.length + 1) :
    culprits_ordered_loop vs i ⦃ r =>
      r = JAM.orderedUniqBy (·.key.toList) ((vs.val.drop (i.val - 1)).map culprit) ⦄ := by
  unfold culprits_ordered_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < vs.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    rw [drop_pred_cons _ _ h1 hlt', List.map_cons, List.map_cons, Spec.Disputes.orderedUniqBy_cons_cons]
    have hj' : vs.val[i.val - 1] = j := by rw [hj]; congr 1; scalar_tac
    have hj1' : vs.val[i.val] = j1 := by rw [hj1]
    rw [hj', hj1']
    step as ⟨b, hb⟩
    have hk : ∀ w : jam_codec.Culprit, (culprit w).key.toList = hashList w.key := fun _ => rfl
    rw [hk, hk, ← hb]
    split
    · rename_i hbt
      step as ⟨i3, hi3⟩
      step with culprits_ordered_loop_spec vs i3 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hbt, Bool.true_and]
      have hi3' : i3.val - 1 = i.val := by scalar_tac
      rw [hi3', List.drop_eq_getElem_cons hlt', hj1', List.map_cons]
    · rename_i hbt
      simp only [WP.spec_ok]
      simp at hbt; simp [hbt]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [Spec.Disputes.orderedUniqBy_short]
    rw [List.length_map]; exact drop_pred_short _ _ (by scalar_tac)
termination_by vs.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem culprits_ordered_spec (vs : Slice jam_codec.Culprit) :
    culprits_ordered vs ⦃ r => r = JAM.orderedUniqBy (·.key.toList) (vs.val.map culprit) ⦄ := by
  unfold culprits_ordered
  step with culprits_ordered_loop_spec vs 1#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem faults_ordered_loop_spec (vs : Slice jam_codec.Fault) (i : Usize) (h1 : 1 ≤ i.val)
    (h2 : i.val ≤ vs.length + 1) :
    faults_ordered_loop vs i ⦃ r =>
      r = JAM.orderedUniqBy (·.key.toList) ((vs.val.drop (i.val - 1)).map fault) ⦄ := by
  unfold faults_ordered_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < vs.val.length := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    rw [drop_pred_cons _ _ h1 hlt', List.map_cons, List.map_cons, Spec.Disputes.orderedUniqBy_cons_cons]
    have hj' : vs.val[i.val - 1] = j := by rw [hj]; congr 1; scalar_tac
    have hj1' : vs.val[i.val] = j1 := by rw [hj1]
    rw [hj', hj1']
    step as ⟨b, hb⟩
    have hk : ∀ w : jam_codec.Fault, (fault w).key.toList = hashList w.key := fun _ => rfl
    rw [hk, hk, ← hb]
    split
    · rename_i hbt
      step as ⟨i3, hi3⟩
      step with faults_ordered_loop_spec vs i3 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hbt, Bool.true_and]
      have hi3' : i3.val - 1 = i.val := by scalar_tac
      rw [hi3', List.drop_eq_getElem_cons hlt', hj1', List.map_cons]
    · rename_i hbt
      simp only [WP.spec_ok]
      simp at hbt; simp [hbt]
  · rename_i hge
    simp only [WP.spec_ok]
    rw [Spec.Disputes.orderedUniqBy_short]
    rw [List.length_map]; exact drop_pred_short _ _ (by scalar_tac)
termination_by vs.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem faults_ordered_spec (vs : Slice jam_codec.Fault) :
    faults_ordered vs ⦃ r => r = JAM.orderedUniqBy (·.key.toList) (vs.val.map fault) ⦄ := by
  unfold faults_ordered
  step with faults_ordered_loop_spec vs 1#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

end Refines.JamDisputes
