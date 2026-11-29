import Refines.JamReports.Pass

/-! # Reports (`crates/jam-reports`): the second pass -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Bridge.Account Bridge.JamCollections Refines.JamCodec
  Refines.JamCollections

/-- A Rust map from hashes to hashes, bridged. -/
abbrev hmap (m : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize)) :
    JAM.OctetDict := sortedMap octets32 octets32 m

@[step] theorem map_has_pair_spec
    (m : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (hm : MapInv octets32 m) (k v : Std.Array U8 32#usize) :
    map_has_pair m k v ⦃ b => b = ((hmap m)[octets32 k]? == some (octets32 v)) ⦄ := by
  unfold map_has_pair
  step with sortedMap_get_octets32 octets32 m k hm as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | w
  · simp
  · step as ⟨b, hb⟩
    rw [hb, ← octets32_eq, ← octets32_eq]
    simp

/-- Membership of a pair in a map's listing is lookup. -/
theorem toList_contains (m : JAM.OctetDict) (k v : List UInt8) :
    m.toList.contains (k, v) = (m[k]? == some v) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  simp

theorem toList_any_fst (m : JAM.OctetDict) (k : List UInt8) :
    m.toList.any (·.1 == k) = m.contains k := by
  rw [Bool.eq_iff_iff, List.any_eq_true, Std.ExtTreeMap.contains_eq_isSome_getElem?]
  constructor
  · rintro ⟨⟨a, b⟩, hm, he⟩
    simp only [beq_iff_eq] at he; subst he
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hm
    simp [hm]
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(k, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv, by simp⟩

theorem contains_flatMap {α β : Type} [BEq β] (l : List α) (f : α → List β) (x : β) :
    (l.flatMap f).contains x = l.any (fun a => (f a).contains x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.contains_append, ih]

theorem any_flatMap' {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).any p = l.any (fun a => (f a).any p) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.any_append, ih]

/-- The recently reported pairs $\beta^\dagger$, from the Rust recent blocks. -/
def recentPairs (recent : List RecentBlock) : List (List UInt8 × List UInt8) :=
  (recent.map recentBlock).flatMap (·.reported.toList)

theorem recent_has_pair_loop_spec (recent : Slice RecentBlock)
    (hr : ∀ y ∈ recent.val, MapInv octets32 y.reported) (k v : Std.Array U8 32#usize)
    (j : Usize) (hj : j.val ≤ recent.length) :
    recent_has_pair_loop recent k v j ⦃ b =>
      b = (recent.val.drop j.val).any (fun y => (hmap y.reported)[octets32 k]? == some (octets32 v)) ⦄ := by
  unfold recent_has_pair_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨rb, hrb⟩
    step with map_has_pair_spec rb.reported (hr rb (by rw [hrb]; exact List.getElem_mem _)) k v
      as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := recent.val) (i := j.val) (by scalar_tac), List.any_cons, ← hrb,
      ← hb]
    split
    · rename_i hb1; simp [hb1]
    · rename_i hb1
      simp only [Bool.not_eq_true] at hb1
      step as ⟨j1, hj1⟩
      step with recent_has_pair_loop_spec recent hr k v j1 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hj1, hb1]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by recent.length - j.val
decreasing_by scalar_decr_tac

/-- Some recent block reports $(k, v)$. -/
@[step] theorem recent_has_pair_spec (recent : Slice RecentBlock)
    (hr : ∀ y ∈ recent.val, MapInv octets32 y.reported) (k v : Std.Array U8 32#usize) :
    recent_has_pair recent k v ⦃ b => b = (recentPairs recent.val).contains (octets32 k, octets32 v) ⦄ := by
  unfold recent_has_pair
  apply WP.spec_mono (recent_has_pair_loop_spec recent hr k v 0#usize (by simp))
  intro b hb
  rw [hb, recentPairs, contains_flatMap, List.any_map]
  simp only [Function.comp_def, recentBlock, toList_contains]
  rfl

theorem recent_has_key_loop_spec (recent : Slice RecentBlock)
    (hr : ∀ y ∈ recent.val, MapInv octets32 y.reported) (k : Std.Array U8 32#usize)
    (j : Usize) (hj : j.val ≤ recent.length) :
    recent_has_key_loop recent k j ⦃ b =>
      b = (recent.val.drop j.val).any (fun y => (hmap y.reported).contains (octets32 k)) ⦄ := by
  unfold recent_has_key_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨rb, hrb⟩
    step with sortedMap_contains_spec _ octets32 octets32 octets32_keyRefines rb.reported k
      (hr rb (by rw [hrb]; exact List.getElem_mem _)) as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := recent.val) (i := j.val) (by scalar_tac), List.any_cons, ← hrb,
      ← hb]
    split
    · rename_i hb1; simp [hb1]
    · rename_i hb1
      simp only [Bool.not_eq_true] at hb1
      step as ⟨j1, hj1⟩
      step with recent_has_key_loop_spec recent hr k j1 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hj1, hb1]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by recent.length - j.val
decreasing_by scalar_decr_tac

/-- Some recent block reports package $k$. -/
@[step] theorem recent_has_key_spec (recent : Slice RecentBlock)
    (hr : ∀ y ∈ recent.val, MapInv octets32 y.reported) (k : Std.Array U8 32#usize) :
    recent_has_key recent k ⦃ b => b = (recentPairs recent.val).any (·.1 == octets32 k) ⦄ := by
  unfold recent_has_key
  apply WP.spec_mono (recent_has_key_loop_spec recent hr k 0#usize (by simp))
  intro b hb
  rw [hb, recentPairs, any_flatMap', List.any_map]
  simp only [Function.comp_def, recentBlock, toList_any_fst]
  rfl

theorem lookups_ok_loop_spec
    (p : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (hp : MapInv octets32 p) (recent : Slice RecentBlock)
    (hr : ∀ y ∈ recent.val, MapInv octets32 y.reported) (l : Slice jam_codec.HashPair)
    (j : Usize) (hj : j.val ≤ l.length) :
    lookups_ok_loop p recent l j ⦃ b => b = ((l.val.drop j.val).map hashPair).all
      (fun e => (hmap p).get? e.1 == some e.2 || (recentPairs recent.val).contains e) ⦄ := by
  unfold lookups_ok_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨hp1, hhp⟩
    step with map_has_pair_spec p hp hp1.key hp1.value as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := l.val) (i := j.val) (by scalar_tac), List.map_cons,
      List.all_cons, ← hhp]
    have e : hashPair hp1 = (octets32 hp1.key, octets32 hp1.value) := by
      simp [hashPair, octets32_eq]
    rw [e, Std.ExtTreeMap.get?_eq_getElem?]
    simp only [← hb]
    split
    · rename_i hb1
      step as ⟨j1, hj1⟩
      step with lookups_ok_loop_spec p hp recent hr l j1 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hj1, hb1]; simp
    · rename_i hb1
      simp only [Bool.not_eq_true] at hb1
      step with recent_has_pair_spec recent hr hp1.key hp1.value as ⟨b1, hb1'⟩
      rw [hb1, ← hb1']
      split
      · rename_i hb2
        step as ⟨j1, hj1⟩
        step with lookups_ok_loop_spec p hp recent hr l j1 (by scalar_tac) as ⟨b2, hb2'⟩
        rw [hb2', hj1, hb2]; simp
      · rename_i hb2
        simp only [Bool.not_eq_true] at hb2
        rw [hb2]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by l.length - j.val
decreasing_by all_goals scalar_decr_tac

theorem prerequisites_ok_loop_spec
    (p : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (hp : MapInv octets32 p) (recent : Slice RecentBlock)
    (hr : ∀ y ∈ recent.val, MapInv octets32 y.reported) (q : Slice (Std.Array U8 32#usize))
    (j : Usize) (hj : j.val ≤ q.length) :
    prerequisites_ok_loop p recent q j ⦃ b => b = ((q.val.drop j.val).map hashList).all
      (fun h => (hmap p).contains h || (recentPairs recent.val).any (·.1 == h)) ⦄ := by
  unfold prerequisites_ok_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step with sortedMap_contains_spec _ octets32 octets32 octets32_keyRefines p a hp as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := q.val) (i := j.val) (by scalar_tac), List.map_cons,
      List.all_cons, ← ha, ← octets32_eq]
    simp only [← hb]
    split
    · rename_i hb1
      step as ⟨j1, hj1⟩
      step with prerequisites_ok_loop_spec p hp recent hr q j1 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hj1, hb1]; simp
    · rename_i hb1
      simp only [Bool.not_eq_true] at hb1
      step with recent_has_key_spec recent hr a as ⟨b1, hb1'⟩
      rw [hb1, ← hb1']
      split
      · rename_i hb2
        step as ⟨j1, hj1⟩
        step with prerequisites_ok_loop_spec p hp recent hr q j1 (by scalar_tac) as ⟨b2, hb2'⟩
        rw [hb2', hj1, hb2]; simp
      · rename_i hb2
        simp only [Bool.not_eq_true] at hb2
        rw [hb2]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by q.length - j.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem code_hash_ok_spec (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : AccountsInv delta) (d : jam_codec.WorkDigest) :
    code_hash_ok delta d ⦃ b => b = (((accountsOf delta).get? (workDigest d).service).map (·.codeHash) ==
      some (workDigest d).codeHash.toList) ⦄ := by
  unfold code_hash_ok
  step with accounts_get delta hd d.service as ⟨o, ho⟩
  simp only [workDigest]
  rw [← ho]
  rcases o with _ | a
  · simp
  · step as ⟨b, hb⟩
    rw [hb]
    simp only [Option.map_some, accountOf, octets32_eq, ablob32_toList]
    simp

theorem code_hashes_ok_loop_spec (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : AccountsInv delta) (ds : Slice jam_codec.WorkDigest) (j : Usize) (hj : j.val ≤ ds.length) :
    code_hashes_ok_loop delta ds j ⦃ b => b = ((ds.val.drop j.val).map workDigest).all
      (fun d => ((accountsOf delta).get? d.service).map (·.codeHash) == some d.codeHash.toList) ⦄ := by
  unfold code_hashes_ok_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨wd, hwd⟩
    step with code_hash_ok_spec delta hd wd as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := ds.val) (i := j.val) (by scalar_tac), List.map_cons,
      List.all_cons, ← hwd, ← hb]
    split
    · rename_i hb1
      step as ⟨j1, hj1⟩
      step with code_hashes_ok_loop_spec delta hd ds j1 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hj1, hb1]; simp
    · rename_i hb1
      simp only [Bool.not_eq_true] at hb1
      rw [hb1]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by ds.length - j.val
decreasing_by scalar_decr_tac

end Refines.JamReports
