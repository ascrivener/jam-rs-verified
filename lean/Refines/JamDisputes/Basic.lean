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

theorem X_VALID_bytes : (X_VALID.val.map fun b => UInt8.ofNat b.val) = JAM.Xvalid := by
  rw [Spec.Disputes.Xvalid_eq]; unfold X_VALID; simp [Std.Array.make]

theorem X_INVALID_bytes : (X_INVALID.val.map fun b => UInt8.ofNat b.val) = JAM.Xinvalid := by
  rw [Spec.Disputes.Xinvalid_eq]; unfold X_INVALID; simp [Std.Array.make]

theorem X_GUARANTEE_bytes : (X_GUARANTEE.val.map fun b => UInt8.ofNat b.val) = JAM.Xguarantee := by
  rw [Spec.Disputes.Xguarantee_eq]; unfold X_GUARANTEE; simp [Std.Array.make]

/-- $\mathsf{X}_v \frown r$. -/
@[step] theorem vote_message_spec (valid : Bool) (r : Std.Array U8 32#usize) :
    vote_message valid r ⦃ m => bytes m = JAM.Xvalidif valid ++ hashList r ∧ m.val.length ≤ 43 ⦄ := by
  unfold vote_message
  split
  · rename_i hv
    step as ⟨s, hs⟩
    step as ⟨m, hm⟩
    step as ⟨s1, hs1⟩
    step as ⟨m1, hm1⟩
    · simp [hm, hs, hs1, Array.to_slice, X_VALID, Std.Array.make]; scalar_tac
    refine ⟨?_, ?_⟩
    · simp [bytes_def, hm1, hm, hs, hs1, Array.to_slice, Spec.Disputes.Xvalidif_eq, hv, X_VALID_bytes,
        hashList, ablob]
    · simp [hm1, hm, hs, hs1, Array.to_slice, X_VALID, Std.Array.make]
  · rename_i hv
    step as ⟨s, hs⟩
    step as ⟨m, hm⟩
    step as ⟨s1, hs1⟩
    step as ⟨m1, hm1⟩
    · simp [hm, hs, hs1, Array.to_slice, X_INVALID, Std.Array.make]; scalar_tac
    refine ⟨?_, ?_⟩
    · simp [bytes_def, hm1, hm, hs, hs1, Array.to_slice, Spec.Disputes.Xvalidif_eq, hv, X_INVALID_bytes,
        hashList, ablob]
    · simp [hm1, hm, hs, hs1, Array.to_slice, X_INVALID, Std.Array.make]

/-- $\mathsf{X}_G \frown r$. -/
@[step] theorem guarantee_message_spec (r : Std.Array U8 32#usize) :
    guarantee_message r ⦃ m => bytes m = JAM.Xguarantee ++ hashList r ∧ m.val.length ≤ 45 ⦄ := by
  unfold guarantee_message
  step as ⟨s, hs⟩
  step as ⟨m, hm⟩
  step as ⟨s1, hs1⟩
  step as ⟨m1, hm1⟩
  · simp [hm, hs, hs1, Array.to_slice, X_GUARANTEE, Std.Array.make]; scalar_tac
  refine ⟨?_, ?_⟩
  · simp [bytes_def, hm1, hm, hs, hs1, Array.to_slice, X_GUARANTEE_bytes, hashList, ablob]
  · simp [hm1, hm, hs, hs1, Array.to_slice, X_GUARANTEE, Std.Array.make]

@[step] theorem epoch_of_spec (slot epoch_len : U32) :
    epoch_of slot epoch_len ⦃ e => e.val = slot.val / epoch_len.val ⦄ := by
  unfold epoch_of
  split
  · rename_i h; simp only [WP.spec_ok]; simp [h]
  · rename_i h
    step as ⟨e, he⟩
    exact he

/-- The number of valid judgments. -/
def validCount (votes : List JAM.Judgment) : Nat := (votes.filter (·.valid)).length

theorem verdict_outcome_loop_spec (votes : Slice jam_codec.Judgment) (t i : Usize)
    (hi : i.val ≤ votes.length) (ht : t.val ≤ i.val) :
    verdict_outcome_loop votes t i ⦃ r =>
      r.val = t.val + validCount ((votes.val.drop i.val).map judgment) ⦄ := by
  unfold verdict_outcome_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨j, hj⟩
    have hd : votes.val.drop i.val = j :: votes.val.drop (i.val + 1) := by
      rw [hj]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd, List.map_cons]
    split
    · rename_i hv
      step as ⟨t1, ht1⟩
      step as ⟨i2, hi2⟩
      step with verdict_outcome_loop_spec votes t1 i2 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, ht1, hi2]
      simp [validCount, List.filter_cons, judgment, hv]; omega
    · rename_i hv
      step as ⟨i2, hi2⟩
      step with verdict_outcome_loop_spec votes t i2 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi2]
      simp [validCount, List.filter_cons, judgment, hv]
  · rename_i hge
    have : votes.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, validCount]
termination_by votes.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem validCount_le (l : List JAM.Judgment) : validCount l ≤ l.length := List.length_filter_le _ _

/-- $V(a, \mathbf{j})$ for `k` judges. -/
@[step] theorem verdict_outcome_spec (k : Usize) (votes : Slice jam_codec.Judgment) :
    verdict_outcome k votes ⦃ r =>
      r.map outcome = JAM.verdictOutcome k.val (votes.val.map judgment) ⦄ := by
  unfold verdict_outcome
  step with verdict_outcome_loop_spec votes 0#usize 0#usize (by simp) (by simp) as ⟨t, ht⟩
  simp only [List.drop_zero] at ht
  have hc : (List.filter (·.valid) (votes.val.map judgment)).length = t.val := by rw [ht]; simp [validCount]
  step*
  all_goals
    rw [Spec.Disputes.verdictOutcome_eq, hc]
    simp only [UScalar.eq_equiv] at *
    rw [show 2 * k.val / 3 + 1 = i6.val by omega, show k.val / 3 = i.val by omega]
    simp_all [outcome]

theorem forM_cons' {α ε : Type} (a : α) (l : List α) (f : α → Except ε Unit) :
    (a :: l).forM f = (match f a with | .error e => .error e | .ok () => l.forM f) := by
  show (do f a; l.forM f) = _
  cases f a <;> rfl

theorem forM_nil' {α ε : Type} (f : α → Except ε Unit) : ([] : List α).forM f = .ok () := rfl

theorem sbytes_to_slice (a : Std.Array U8 32#usize) : sbytes (Std.Array.to_slice a) = hashList a := by
  simp [Array.to_slice, hashList, ablob]

theorem sbytes_to_slice64 (a : Std.Array U8 64#usize) : sbytes (Std.Array.to_slice a) = (ablob a).toList := by
  simp [Array.to_slice, ablob]

theorem sbytes_deref (m : alloc.vec.Vec U8) : sbytes (alloc.vec.Vec.deref m) = bytes m := by
  simp [alloc.vec.Vec.deref]

/-- The judgments' loop from index `i`: `Spec.Disputes.checkVote` on each in turn. -/
theorem check_votes_loop_spec {E : Type} (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (keys : Slice (Std.Array U8 32#usize))
    (v : jam_codec.Verdict) (i : Usize) (hi : i.val ≤ v.votes.length) :
    check_votes_loop einst keys v i ⦃ r => disputesUnit r =
      ((v.votes.val.drop i.val).map judgment).forM
        (Spec.Disputes.checkVote c (keys.val.map hashList) (hashList v.target)) ⦄ := by
  unfold check_votes_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨j, hj⟩
    have hd : v.votes.val.drop i.val = j :: v.votes.val.drop (i.val + 1) := by
      rw [hj]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd, List.map_cons, forM_cons']
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = j.index.val := by rw [hi2]; simp
    unfold Spec.Disputes.checkVote
    split
    · rename_i hge
      have : ¬ (judgment j).index < (keys.val.map hashList).length := by
        simp [judgment]; scalar_tac
      simp only [this, not_false_eq_true, ↓reduceIte, WP.spec_ok]; rfl
    · rename_i hlt2
      have hlt' : (judgment j).index < (keys.val.map hashList).length := by
        simp [judgment]; scalar_tac
      simp only [hlt', not_true_eq_false, ↓reduceIte]
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = j.index.val := by rw [hi4]; simp
      step as ⟨a, ha⟩
      step as ⟨s, hs⟩
      step with vote_message_spec j.valid v.target as ⟨m, hm, hml⟩
      step as ⟨s2, hs2⟩
      have hm64 : (alloc.vec.Vec.deref m).length + 64 ≤ Usize.max := by
        simp [alloc.vec.Vec.deref]; scalar_tac
      step with hE s (alloc.vec.Vec.deref m) s2 hm64 as ⟨b, hb⟩
      have hk : sbytes s = (keys.val.map hashList).getD (judgment j).index [] := by
        rw [hs, sbytes_to_slice, ha, List.getD_eq_getElem _ _ hlt']
        simp [judgment, hi4v]
      rw [hk, sbytes_deref, hm, hs2, sbytes_to_slice64] at hb
      have hb' : b = c.edVerify ((keys.val.map hashList).getD (judgment j).index [])
          (JAM.Xvalidif (judgment j).valid ++ hashList v.target) (judgment j).signature.toList := hb
      rw [hb']
      split
      · rename_i hv
        simp only [hv, not_true_eq_false, ↓reduceIte]
        step as ⟨i5, hi5⟩
        step with check_votes_loop_spec einst c hE keys v i5 (by scalar_tac) as ⟨r, hr⟩
        rw [hr, hi5]; rfl
      · rename_i hv
        simp only [hv, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, WP.spec_ok]; rfl
  · rename_i hge
    have : v.votes.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp only [this, List.map_nil, forM_nil', WP.spec_ok]; rfl
termination_by v.votes.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem age_ok_spec (age e : U64) (h : age.val < 2 ^ 32) :
    age_ok age e ⦃ b => b = decide (age.val = e.val ∨ age.val + 1 = e.val) ⦄ := by
  unfold age_ok
  split
  · rename_i h1; simp only [WP.spec_ok]; simp [h1]
  · rename_i h1
    have : age.val ≠ e.val := fun he => h1 (UScalar.eq_of_val_eq he)
    step as ⟨i, hi⟩
    simp [UScalar.eq_equiv, hi, this]

theorem contains_sortedSet (s : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hs : SetInv octets32 s) (r : Std.Array U8 32#usize) :
    jam_collections.SortedSet.contains jam_collections.ArrayU832.Insts.Jam_collectionsKey s r ⦃ b =>
      b = (sortedSet octets32 s).contains (hashList r) ⦄ := by
  rw [Disputes.hashList_eq_octets32]
  exact sortedSet_contains_spec _ octets32 octets32_keyRefines s r hs

@[step] theorem already_judged_spec (psi : DisputesState) (hψ : StateInv psi) (r : Std.Array U8 32#usize) :
    already_judged psi r ⦃ b => b = Spec.Disputes.alreadyJudged (disputesState psi) (hashList r) ⦄ := by
  unfold already_judged Spec.Disputes.alreadyJudged
  step with contains_sortedSet psi.good hψ.1 r as ⟨b, hb⟩
  split
  · rename_i h; simp only [WP.spec_ok]; simp [disputesState, ← hb, h]
  · rename_i h
    step with contains_sortedSet psi.bad hψ.2.1 r as ⟨b1, hb1⟩
    split
    · rename_i h1; simp only [WP.spec_ok]; simp [disputesState, ← hb, ← hb1, h, h1]
    · rename_i h1
      step with contains_sortedSet psi.wonky hψ.2.2.1 r as ⟨b2, hb2⟩
      simp [disputesState, ← hb, ← hb1, ← hb2, h, h1]

theorem judgeKeys_bridge (params : JAM.Params) (slot epoch_len : U32) (hepoch : params.epochLen = epoch_len.val)
    (a b : Slice (Std.Array U8 32#usize)) (age : Nat) :
    JAM.judgeKeys params (disputesInput slot a b) age =
      if age = slot.val / epoch_len.val then a.val.map hashList else b.val.map hashList := by
  rw [Spec.Disputes.judgeKeys_eq]; simp [disputesInput, hepoch]

/-- **One verdict's conditions** (jam-lean `checkVerdict`), in jam-lean's order. -/
@[step] theorem check_verdict_spec {E : Type} (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (params : JAM.Params) (epoch_len slot : U32)
    (hepoch : params.epochLen = epoch_len.val)
    (active_ed previous_ed : Slice (Std.Array U8 32#usize)) (psi : DisputesState) (hψ : StateInv psi)
    (v : jam_codec.Verdict) :
    check_verdict einst epoch_len slot active_ed previous_ed psi v ⦃ r => disputesUnit r =
      JAM.checkVerdict params c (disputesInput slot active_ed previous_ed) (disputesState psi)
        (verdict v) ⦄ := by
  rw [Spec.Disputes.checkVerdict_eq]
  unfold check_verdict
  have hslot : (disputesInput slot active_ed previous_ed).slot / params.epochLen =
      slot.val / epoch_len.val := by simp [disputesInput, hepoch]
  rw [hslot, judgeKeys_bridge params slot epoch_len hepoch]
  have hage : (verdict v).age = v.age.val := rfl
  have hvotes : (verdict v).votes = v.votes.val.map judgment := rfl
  have htarget : (verdict v).target.toList = hashList v.target := rfl
  rw [hage, hvotes, htarget]
  step as ⟨i, hi⟩
  step as ⟨e, he⟩
  have hev : e.val = slot.val / epoch_len.val := by rw [he]; simp [hi]
  step as ⟨age, hagec⟩
  have hav : age.val = v.age.val := by rw [hagec]; simp
  step with age_ok_spec age e (by scalar_tac) as ⟨b, hb⟩
  rw [hb, hav, hev]
  by_cases h1 : v.age.val = slot.val / epoch_len.val ∨ v.age.val + 1 = slot.val / epoch_len.val
  · simp only [h1, decide_true, ↓reduceIte, not_true_eq_false]
    step with votes_ordered_spec (alloc.vec.Vec.deref v.votes) as ⟨b1, hb1⟩
    have hdv : (alloc.vec.Vec.deref v.votes).val = v.votes.val := by simp [alloc.vec.Vec.deref]
    rw [hdv] at hb1
    rw [← hb1]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; rfl
    · simp only [↓reduceIte, Bool.true_eq_false]
      -- the keys
      have hkeys : ∀ (P : Prop) [Decidable P], (if P then active_ed.val.map hashList else previous_ed.val.map hashList) =
          (if P then active_ed else previous_ed).val.map hashList := by
        intro P _; split <;> rfl
      have hcond : (age = e) ↔ v.age.val = slot.val / epoch_len.val := by
        rw [UScalar.eq_equiv, hav, hev]
      rw [hkeys]
      have hK : (if age = e then ok active_ed else ok previous_ed) =
          ok (if v.age.val = slot.val / epoch_len.val then active_ed else previous_ed) := by
        by_cases hc : v.age.val = slot.val / epoch_len.val
        · simp only [hcond.mpr hc, hc, ↓reduceIte]
        · have : ¬ age = e := fun h => hc (hcond.mp h)
          simp only [this, hc, ↓reduceIte]
      simp only [hK, bind_tc_ok]
      generalize (if v.age.val = slot.val / epoch_len.val then active_ed else previous_ed) = K
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      have hcount : i10.val = 2 * K.length / 3 + 1 := by scalar_tac
      try simp only [List.length_map]
      split
      · rename_i hne
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hne
        have : ¬ v.votes.val.length = 2 * K.length / 3 + 1 := by
          intro h; apply hne; scalar_tac
        simp only [this, not_false_eq_true, ↓reduceIte, WP.spec_ok]; rfl
      · rename_i hne
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Bool.not_eq_true, bne_eq_false_iff_eq] at hne
        have : v.votes.val.length = 2 * K.length / 3 + 1 := by scalar_tac
        simp only [this, not_true_eq_false, ↓reduceIte]
        step with check_votes_loop_spec einst c hE K v 0#usize (by simp) as ⟨r, hr⟩
        simp only [List.drop_zero] at hr
        rw [← hr]
        rcases r with ⟨⟩ | err
        · simp only [disputesUnit]
          step with already_judged_spec psi hψ v.target as ⟨b2, hb2⟩
          rw [← hb2]
          cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            step with verdict_outcome_spec K.len (alloc.vec.Vec.deref v.votes) as ⟨o, ho⟩
            rw [hdv] at ho
            have hkl : K.len.val = K.length := by simp
            rw [hkl] at ho
            rw [← ho]
            rcases o with _ | o <;> simp [core.option.Option.is_none, disputesUnit, disputesError]
          · simp only [↓reduceIte, WP.spec_ok]; rfl
        · simp only [WP.spec_ok]; rfl
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, WP.spec_ok]; rfl

/-- Every verdict from index `i` checked in turn. -/
theorem check_verdicts_loop_spec {E : Type} (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (params : JAM.Params) (epoch_len slot : U32)
    (hepoch : params.epochLen = epoch_len.val)
    (active_ed previous_ed : Slice (Std.Array U8 32#usize)) (psi : DisputesState) (hψ : StateInv psi)
    (vs : Slice jam_codec.Verdict) (i : Usize) (hi : i.val ≤ vs.length) :
    check_verdicts_loop einst epoch_len slot active_ed previous_ed psi vs i ⦃ r => disputesUnit r =
      ((vs.val.drop i.val).map verdict).forM
        (JAM.checkVerdict params c (disputesInput slot active_ed previous_ed) (disputesState psi)) ⦄ := by
  unfold check_verdicts_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨v, hv⟩
    have hd : vs.val.drop i.val = v :: vs.val.drop (i.val + 1) := by
      rw [hv]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd, List.map_cons, forM_cons']
    step with check_verdict_spec einst c hE params epoch_len slot hepoch active_ed previous_ed psi hψ v
      as ⟨r, hr⟩
    rw [← hr]
    rcases r with ⟨⟩ | e
    · simp only [disputesUnit]
      step as ⟨i2, hi2⟩
      step with check_verdicts_loop_spec einst c hE params epoch_len slot hepoch active_ed previous_ed
        psi hψ vs i2 (by scalar_tac) as ⟨r2, hr2⟩
      show disputesUnit r2 = _
      rw [hr2, hi2]
    · simp only [disputesUnit, WP.spec_ok]
  · rename_i hge
    have : vs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp only [this, List.map_nil, forM_nil', WP.spec_ok]; rfl
termination_by vs.length - i.val
decreasing_by scalar_decr_tac

/-- The jam-lean entry of $\mathbf{v}$ for one verdict. -/
def entryOf (params : JAM.Params) (dIn : JAM.DisputesInput) (v : JAM.Verdict) :
    Option (List UInt8 × JAM.Outcome) :=
  (JAM.verdictOutcome (JAM.judgeKeys params dIn v.age).length v.votes).map (v.target.toList, ·)

theorem verdicts_loop_spec (params : JAM.Params) (epoch_len slot : U32)
    (hepoch : params.epochLen = epoch_len.val)
    (active_ed previous_ed : Slice (Std.Array U8 32#usize)) (vs : Slice jam_codec.Verdict) (e : U32)
    (he : e.val = slot.val / epoch_len.val)
    (out : alloc.vec.Vec (Std.Array U8 32#usize × Outcome)) (i : Usize) (hi : i.val ≤ vs.length)
    (hout : out.length ≤ i.val) :
    verdicts_loop active_ed previous_ed vs e out i ⦃ r =>
      r.map (fun w => w.val.map verdictEntry) =
        (((vs.val.drop i.val).map verdict).mapM (entryOf params (disputesInput slot active_ed previous_ed))).map
          (out.val.map verdictEntry ++ ·) ⦄ := by
  unfold verdicts_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨v, hv⟩
    have hd : vs.val.drop i.val = v :: vs.val.drop (i.val + 1) := by
      rw [hv]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd, List.map_cons, List.mapM_cons]
    have hK : (if v.age = e then ok active_ed else ok previous_ed) =
        ok (if v.age.val = slot.val / epoch_len.val then active_ed else previous_ed) := by
      by_cases hc : v.age.val = slot.val / epoch_len.val
      · have : v.age = e := UScalar.eq_of_val_eq (by rw [hc, he])
        rw [if_pos this, if_pos hc]
      · have : ¬ v.age = e := fun h => hc (by rw [h, he])
        rw [if_neg this, if_neg hc]
    simp only [hK, bind_tc_ok]
    have hent : entryOf params (disputesInput slot active_ed previous_ed) (verdict v) =
        (JAM.verdictOutcome (if v.age.val = slot.val / epoch_len.val then active_ed else previous_ed).length
          (v.votes.val.map judgment)).map (hashList v.target, ·) := by
      unfold entryOf
      rw [judgeKeys_bridge params slot epoch_len hepoch]
      have hage : (verdict v).age = v.age.val := rfl
      rw [hage]
      by_cases hc : v.age.val = slot.val / epoch_len.val
      · rw [if_pos hc, if_pos hc, List.length_map]; rfl
      · rw [if_neg hc, if_neg hc, List.length_map]; rfl
    rw [hent]
    step with verdict_outcome_spec _ (alloc.vec.Vec.deref v.votes) as ⟨o, ho⟩
    have hdv : (alloc.vec.Vec.deref v.votes).val = v.votes.val := by simp [alloc.vec.Vec.deref]
    have hkl : ∀ K : Slice (Std.Array U8 32#usize), K.len.val = K.length := by intro K; simp
    rw [hdv, hkl] at ho
    rw [← ho]
    rcases o with _ | o
    · simp
    · simp only [Option.map_some, Option.bind_some]
      step as ⟨out1, hout1⟩
      step as ⟨i3, hi3⟩
      step with verdicts_loop_spec params epoch_len slot hepoch active_ed previous_ed vs e he out1 i3
        (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hi3, hout1]
      cases (List.map verdict (List.drop (↑i + 1) ↑vs)).mapM
          (entryOf params (disputesInput slot active_ed previous_ed)) <;> simp [verdictEntry]
  · rename_i hge
    have : vs.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]
termination_by vs.length - i.val
decreasing_by scalar_decr_tac

/-- $\mathbf{v}$: the Rust `verdicts` is jam-lean's. -/
@[step] theorem verdicts_spec (params : JAM.Params) (epoch_len slot : U32)
    (hepoch : params.epochLen = epoch_len.val)
    (active_ed previous_ed : Slice (Std.Array U8 32#usize)) (vs : Slice jam_codec.Verdict) :
    jam_disputes.verdicts epoch_len slot active_ed previous_ed vs ⦃ r =>
      r.map (fun w => w.val.map verdictEntry) =
        JAM.verdicts params (disputesInput slot active_ed previous_ed) (vs.val.map verdict) ⦄ := by
  unfold jam_disputes.verdicts
  step as ⟨e, he⟩
  step with verdicts_loop_spec params epoch_len slot hepoch active_ed previous_ed vs e he (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp) as ⟨r, hr⟩
  rw [hr, Spec.Disputes.verdicts_eq]
  simp only [List.drop_zero]
  have : ∀ (w : Option (List (List UInt8 × JAM.Outcome))),
      w.map ((alloc.vec.Vec.new (Std.Array U8 32#usize × Outcome)).val.map verdictEntry ++ ·) = w := by
    intro w; cases w <;> simp
  rw [this]; rfl

end Refines.JamDisputes
