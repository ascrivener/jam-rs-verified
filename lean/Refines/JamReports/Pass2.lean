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

/-- What the transition assumes of the input's collections: their order invariants (established by
    jam-collections' checked constructors and the decoder). -/
def InputInv (i : ReportsInput) : Prop :=
  SetInv octets32 i.offenders ∧ SetInv octets32 i.known ∧ ∀ y ∈ i.recent.val, MapInv octets32 y.reported

@[simp] theorem cast_u64_u32' (x : U32) : (UScalar.cast .U64 x).val = x.val := cast_u64_u32 x

theorem second_pass_loop_spec {A : Type} (ainst : LookupAnchor A) (g : JAM.RefineContext → Bool)
    (hA : AnchorRefines ainst.known g) (params : jam_work.Params) (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (p : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (hp : MapInv octets32 p) (xs : Slice jam_codec.Guarantee) (hall : ∀ x ∈ xs.val, GuaranteeOk x)
    (j : Usize) (hj : j.val ≤ xs.length) :
    second_pass_loop ainst params i delta p xs j ⦃ res =>
      unitResult res = Spec.Reports.secondPass (paramsOf params) (reportsInput i g) (accountsOf delta)
        (hmap p) (recentPairs i.recent.val) ((xs.val.drop j.val).map (·.report) |>.map workReport) ⦄ := by
  unfold second_pass_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    have hxok : GuaranteeOk x := hall x (by rw [hx]; exact List.getElem_mem _)
    rw [List.drop_eq_getElem_cons (l := xs.val) (i := j.val) (by scalar_tac), List.map_cons, List.map_cons,
      ← hx, Spec.Reports.secondPass, Spec.Reports.reportStep_eq]
    step with check_anchor_spec (alloc.vec.Vec.deref i.recent) x.report.context as ⟨ra, hra⟩
    have hrec : (reportsInput i g).recent = (alloc.vec.Vec.deref i.recent).val.map recentBlock := by
      simp [reportsInput]
    have hctx : (workReport x.report).context = refineContext x.report.context := rfl
    rw [hrec, hctx, ← hra]
    rcases ra with u | e
    · simp only [unitResult]
      have hr' : ∀ y ∈ (alloc.vec.Vec.deref i.recent).val, MapInv octets32 y.reported := by
        simpa using hi.2.2
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hl1 := u32_lt x.report.context.lookup_anchor_slot
      have hl2 := u32_lt params.max_lookup_anchor_age
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have e1 : (refineContext x.report.context).lookupAnchorSlot = x.report.context.lookup_anchor_slot.val := rfl
      have e2 : (paramsOf params).maxLookupAnchorAge = params.max_lookup_anchor_age.val := rfl
      have e3 : (reportsInput i g).slot = i.slot.val := rfl
      split
      · rename_i hlt2
        simp only [UScalar.lt_equiv, hi4, hi2, hi3, hi5, cast_u64_u32'] at hlt2
        have : ¬ (refineContext x.report.context).lookupAnchorSlot + (paramsOf params).maxLookupAnchorAge ≥
            (reportsInput i g).slot := by rw [e1, e2, e3]; omega
        simp only [this, not_false_eq_true, ↓reduceIte]; simp [unitResult, reportsError]
      rename_i hge
      simp only [UScalar.lt_equiv, hi4, hi2, hi3, hi5, cast_u64_u32', not_lt] at hge
      have : (refineContext x.report.context).lookupAnchorSlot + (paramsOf params).maxLookupAnchorAge ≥
          (reportsInput i g).slot := by rw [e1, e2, e3]; omega
      simp only [this, not_true_eq_false, ↓reduceIte]
      step with hA x.report.context as ⟨b, hb⟩
      have hk : (reportsInput i g).lookupAnchorKnown (refineContext x.report.context) =
          g (refineContext x.report.context) := rfl
      rw [hk, ← hb]
      by_cases hb1 : b = true
      · simp only [hb1, not_true_eq_false, ↓reduceIte]
        step with sortedSet_contains_spec _ octets32 octets32_keyRefines i.known x.report.spec.package_hash
          hi.2.1 as ⟨b1, hb1'⟩
        have hkn : (reportsInput i g).known.contains (workReport x.report).spec.packageHash.toList =
            (sortedSet octets32 i.known).contains (octets32 x.report.spec.package_hash) := by
          simp [reportsInput, workReport, availabilitySpec, octets32]
        rw [hkn, ← hb1']
        by_cases hb2 : b1 = true
        · simp only [hb2, ↓reduceIte]; simp [unitResult, reportsError]
        simp only [Bool.not_eq_true] at hb2
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        unfold jam_codec.HashDict.as_slice
        try simp only [bind_tc_ok]
        unfold lookups_ok
        step with lookups_ok_loop_spec p hp (alloc.vec.Vec.deref i.recent) hr'
          (alloc.vec.Vec.deref x.report.segment_root_lookup) 0#usize (by simp) as ⟨b2, hb2'⟩
        have hseg : (workReport x.report).segmentRootLookup.toList =
            (alloc.vec.Vec.deref x.report.segment_root_lookup).val.map hashPair := by
          simp only [workReport, hashDict, deref_val]
          exact Spec.toList_ofList_of_sorted_keys _ hxok.1.2
        rw [hseg]
        have h0 : (0#usize : Usize).val = 0 := rfl
        simp only [h0, List.drop_zero, deref_val] at hb2' ⊢
        rw [← hb2']
        by_cases hb3 : b2 = true
        · simp only [hb3, not_true_eq_false, ↓reduceIte]
          unfold jam_codec.HashSet.as_slice
          try simp only [bind_tc_ok]
          unfold prerequisites_ok
          step with prerequisites_ok_loop_spec p hp (alloc.vec.Vec.deref i.recent) hr'
            (alloc.vec.Vec.deref x.report.context.prerequisites) 0#usize (by simp) as ⟨b3, hb3'⟩
          have hpre : (refineContext x.report.context).prerequisites.toList =
              (alloc.vec.Vec.deref x.report.context.prerequisites).val.map hashList := by
            simp only [refineContext, hashSet, deref_val]
            exact Spec.toList_ofList_of_sorted _ hxok.1.1
          rw [hpre]
          simp only [h0, List.drop_zero, deref_val] at hb3' ⊢
          rw [← hb3']
          by_cases hb4 : b3 = true
          · simp only [hb4, not_true_eq_false, ↓reduceIte]
            unfold code_hashes_ok
            step with code_hashes_ok_loop_spec delta hd (alloc.vec.Vec.deref x.report.digests) 0#usize
              (by simp) as ⟨b4, hb4'⟩
            have hdig : (workReport x.report).digests = (alloc.vec.Vec.deref x.report.digests).val.map
                workDigest := by simp [workReport]
            rw [hdig]
            simp only [h0, List.drop_zero, deref_val] at hb4' ⊢
            rw [← hb4']
            by_cases hb5 : b4 = true
            · simp only [hb5, not_true_eq_false, ↓reduceIte]
              step as ⟨j1, hj1⟩
              step with second_pass_loop_spec ainst g hA params i hi delta hd p hp xs hall j1
                (by scalar_tac) as ⟨res, hres⟩
              rw [hj1] at hres
              rw [← hres]; rfl
            · simp only [Bool.not_eq_true] at hb5
              simp only [hb5, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
              simp [unitResult, reportsError]
          · simp only [Bool.not_eq_true] at hb4
            simp only [hb4, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
            simp [unitResult, reportsError]
        · simp only [Bool.not_eq_true] at hb3
          simp only [hb3, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          simp [unitResult, reportsError]
      · simp only [Bool.not_eq_true] at hb1
        simp only [hb1, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
        simp [unitResult, reportsError]
    · simp [unitResult]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by xs.length - j.val
decreasing_by scalar_decr_tac

end Refines.JamReports
