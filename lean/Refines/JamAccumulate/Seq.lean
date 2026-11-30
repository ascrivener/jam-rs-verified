import Refines.JamAccumulate.AccPar

/-! # Δ+ refines jam-lean's `accSeq` (GP v0.8.1 eq. `accseq`)

`crates/jam-accumulate/src/seq.rs` against jam-lean's `accSeq`, through `Spec.Acc.accSeq_succ_eq` and
`roundSplit`. Hypotheses: `SeqFits` (balances) and `SeqOK` (`SeqOK.lean`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.SeqR

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Bridge.Acc Bridge.Work Bridge.Pvm
  Refines.JamPvm Refines.JamAccumulate Refines.JamCollections Refines.JamAccumulate.PsiA
  Refines.JamAccumulate.Delta Refines.JamAccumulate.Seq Refines.JamAccumulate.AccPar

/-! ## Gas sums -/

theorem fixed_gas_loop0_spec (t : Slice jam_work.DeferredTransfer) :
    ∀ (g : I128) (k : Usize), k.val ≤ t.length → 0 ≤ g.val →
      g.val + ((((t.val.drop k.val).map (·.gas.val)).sum : Nat) : Int) < 2 ^ 126 →
      seq.fixed_gas_loop0 t g k ⦃ x => x.val = g.val + ((((t.val.drop k.val).map (·.gas.val)).sum : Nat) : Int) ⦄ := by
  intro g k hk hg hb
  unfold seq.fixed_gas_loop0
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    have hd : t.val.drop k.val = t.val[k.val] :: t.val.drop (k.val + 1) := List.drop_eq_getElem_cons hlt
    rw [hd] at hb ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hb ⊢
    step as ⟨dt, hdt⟩
    rw [← hdt] at hb ⊢
    step with UScalar.hcast_inBounds_spec .I128 dt.gas (by scalar_tac) as ⟨i1, hi1⟩
    step as ⟨g1, hg1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (fixed_gas_loop0_spec t g1 k1 (by scalar_tac) (by scalar_tac)
      (by rw [hk1, hg1, hi1]; push_cast at hb ⊢; omega))
    intro x hx; rw [hx, hk1, hg1, hi1]; push_cast; ring
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by g k => t.length - k.val
decreasing_by scalar_decr_tac

theorem fixed_gas_loop1_spec (fs : Slice (jam_collections.Entry U32 U64)) :
    ∀ (g : I128) (k : Usize), k.val ≤ fs.length → 0 ≤ g.val →
      g.val + ((((fs.val.drop k.val).map (·.value.val)).sum : Nat) : Int) < 2 ^ 126 →
      seq.fixed_gas_loop1 g fs k ⦃ x => x.val = g.val + ((((fs.val.drop k.val).map (·.value.val)).sum : Nat) : Int) ⦄ := by
  intro g k hk hg hb
  unfold seq.fixed_gas_loop1
  simp only []
  split
  · have hlt : k.val < fs.val.length := by scalar_tac
    have hd : fs.val.drop k.val = fs.val[k.val] :: fs.val.drop (k.val + 1) := List.drop_eq_getElem_cons hlt
    rw [hd] at hb ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hb ⊢
    step as ⟨dt, hdt⟩
    rw [← hdt] at hb ⊢
    step with UScalar.hcast_inBounds_spec .I128 dt.value (by scalar_tac) as ⟨i1, hi1⟩
    step as ⟨g1, hg1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (fixed_gas_loop1_spec fs g1 k1 (by scalar_tac) (by scalar_tac)
      (by rw [hk1, hg1, hi1]; push_cast at hb ⊢; omega))
    intro x hx; rw [hx, hk1, hg1, hi1]; push_cast; ring
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by g k => fs.length - k.val
decreasing_by scalar_decr_tac

theorem report_gas_limit_loop_spec (w : jam_codec.WorkReport) :
    ∀ (g : I128) (k : Usize), k.val ≤ w.digests.length → 0 ≤ g.val →
      g.val + ((((w.digests.val.drop k.val).map (·.gas_limit.val)).sum : Nat) : Int) < 2 ^ 126 →
      seq.report_gas_limit_loop w g k ⦃ x =>
        x.val = g.val + ((((w.digests.val.drop k.val).map (·.gas_limit.val)).sum : Nat) : Int) ⦄ := by
  intro g k hk hg hb
  unfold seq.report_gas_limit_loop
  simp only []
  split
  · have hlt : k.val < w.digests.val.length := by scalar_tac
    have hd : w.digests.val.drop k.val = w.digests.val[k.val] :: w.digests.val.drop (k.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd] at hb ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hb ⊢
    step as ⟨dt, hdt⟩
    rw [← hdt] at hb ⊢
    step with UScalar.hcast_inBounds_spec .I128 dt.gas_limit (by scalar_tac) as ⟨i1, hi1⟩
    step as ⟨g1, hg1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (report_gas_limit_loop_spec w g1 k1 (by scalar_tac) (by scalar_tac)
      (by rw [hk1, hg1, hi1]; push_cast at hb ⊢; omega))
    intro x hx; rw [hx, hk1, hg1, hi1]; push_cast; ring
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by g k => w.digests.length - k.val
decreasing_by scalar_decr_tac

theorem gas_after_loop0_spec (t : Slice jam_work.DeferredTransfer) :
    ∀ (g : I128) (k : Usize), k.val ≤ t.length → -2 ^ 126 < g.val →
      g.val + ((((t.val.drop k.val).map (·.gas.val)).sum : Nat) : Int) < 2 ^ 126 →
      seq.gas_after_loop0 t g k ⦃ x => x.val = g.val + ((((t.val.drop k.val).map (·.gas.val)).sum : Nat) : Int) ⦄ := by
  intro g k hk hg hb
  unfold seq.gas_after_loop0
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    have hd : t.val.drop k.val = t.val[k.val] :: t.val.drop (k.val + 1) := List.drop_eq_getElem_cons hlt
    rw [hd] at hb ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hb ⊢
    step as ⟨dt, hdt⟩
    rw [← hdt] at hb ⊢
    step with UScalar.hcast_inBounds_spec .I128 dt.gas (by scalar_tac) as ⟨i1, hi1⟩
    step as ⟨g1, hg1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (gas_after_loop0_spec t g1 k1 (by scalar_tac) (by scalar_tac)
      (by rw [hk1, hg1, hi1]; push_cast at hb ⊢; omega))
    intro x hx; rw [hx, hk1, hg1, hi1]; push_cast; ring
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by g k => t.length - k.val
decreasing_by scalar_decr_tac

theorem gas_after_loop1_spec (u : Slice (U32 × U64)) :
    ∀ (g : I128) (k : Usize), k.val ≤ u.length → g.val < 2 ^ 126 →
      -2 ^ 126 < g.val - ((((u.val.drop k.val).map (·.2.val)).sum : Nat) : Int) →
      seq.gas_after_loop1 u g k ⦃ x => x.val = g.val - ((((u.val.drop k.val).map (·.2.val)).sum : Nat) : Int) ⦄ := by
  intro g k hk hg hb
  unfold seq.gas_after_loop1
  simp only []
  split
  · have hlt : k.val < u.val.length := by scalar_tac
    have hd : u.val.drop k.val = u.val[k.val] :: u.val.drop (k.val + 1) := List.drop_eq_getElem_cons hlt
    rw [hd] at hb ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hb ⊢
    step as ⟨a, c, hdt⟩
    rw [← hdt] at hb ⊢
    simp only [] at hb ⊢
    step with UScalar.hcast_inBounds_spec .I128 c (by scalar_tac) as ⟨i1, hi1⟩
    step as ⟨g1, hg1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (gas_after_loop1_spec u g1 k1 (by scalar_tac) (by scalar_tac)
      (by rw [hk1, hg1, hi1]; push_cast at hb ⊢; omega))
    intro x hx; rw [hx, hk1, hg1, hi1]; push_cast; ring
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by g k => u.length - k.val
decreasing_by scalar_decr_tac

/-! ## The round split -/

theorem extTreeMap_values_eq {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    (t : Std.ExtTreeMap α β cmp) : t.values = t.toList.map Prod.snd := by
  rcases t with ⟨inner⟩
  show inner.values = (Std.ExtDTreeMap.Const.toList inner).map Prod.snd
  induction inner using Std.ExtDTreeMap.inductionOn with
  | mk m =>
    show m.values = (Std.DTreeMap.Const.toList m).map Prod.snd
    have h := Std.DTreeMap.Const.foldr_eq_foldr_toList (t := m)
      (f := fun (_ : α) (v : β) (l : List β) => v :: l) (init := [])
    show m.foldr (fun _ v l => v :: l) [] = _
    rw [h]
    induction (Std.DTreeMap.Const.toList m) with
    | nil => rfl
    | cons x xs ih => simp [ih]

/-- jam-lean's fixed gas of a round. -/
abbrev fixedJ (T : List JAM.DeferredTransfer) (F : Std.ExtTreeMap Nat Nat) : Int :=
  ((T.map (·.gas)).sum + F.values.sum : Nat)

/-- jam-lean's gas of the first `k` reports. -/
abbrev prefixJ (Rr : List JAM.WorkReport) (k : Nat) : Int :=
  ((Rr.take k).flatMap fun w => w.digests.map (·.gasLimit)).sum

/-- jam-lean's report count $i$. -/
abbrev fitJ (g : Int) (T : List JAM.DeferredTransfer) (Rr : List JAM.WorkReport) (F : Std.ExtTreeMap Nat Nat) :
    Nat :=
  ((List.range (Rr.length + 1)).filter fun k => prefixJ Rr k + fixedJ T F ≤ g).getLast?.getD 0

theorem roundSplit_fst (g : Int) (T : List JAM.DeferredTransfer) (Rr : List JAM.WorkReport) (E : JAM.PartialState)
    (F : Std.ExtTreeMap Nat Nat) : (Spec.Acc.roundSplit g T Rr E F).1 = fitJ g T Rr F := rfl

theorem values_sortedMap (f : jam_collections.SortedMap U32 U64) (hf : MapInv u32Nat f) :
    (sortedMap u32Nat (·.val) f).values = f.val.map (·.value.val) := by
  rw [extTreeMap_values_eq, sortedMap_toList u32Nat _ f hf]; simp [entry]

theorem fixed_gas_spec (t : Slice jam_work.DeferredTransfer) (f : jam_collections.SortedMap U32 U64)
    (hf : MapInv u32Nat f) (hb : (t.val.map (·.gas.val)).sum + (f.val.map (·.value.val)).sum < 2 ^ 126) :
    seq.fixed_gas t f ⦃ x => x.val = fixedJ (t.val.map transferOf) (sortedMap u32Nat (·.val) f) ⦄ := by
  unfold seq.fixed_gas
  step with fixed_gas_loop0_spec t 0#i128 0#usize (by simp) (by simp) (by simp [-Nat.cast_list_sum]; omega) as ⟨g, hg⟩
  simp only [jam_collections.SortedMap.as_slice, bind_ok]
  have hv : (alloc.vec.Vec.deref f).val = f.val := by simp [alloc.vec.Vec.deref]
  have h0 : ((0#i128 : I128).val) = 0 := rfl
  have hz : ((0#usize : Usize).val) = 0 := rfl
  simp only [hz, List.drop_zero, h0, zero_add] at hg
  apply WP.spec_mono (fixed_gas_loop1_spec _ g 0#usize (by simp) (by rw [hg]; positivity)
    (by simp only [hv, hg, hz, List.drop_zero]; push_cast [-Nat.cast_list_sum]; omega))
  intro x hx
  rw [hx, hg]
  simp only [hv, hz, List.drop_zero, fixedJ, values_sortedMap f hf, List.map_map]
  push_cast [-Nat.cast_list_sum]
  simp [transferOf, Function.comp_def]

theorem report_gas_limit_spec (w : jam_codec.WorkReport)
    (hb : (w.digests.val.map (·.gas_limit.val)).sum < 2 ^ 126) :
    seq.report_gas_limit w ⦃ x => x.val = (((workReport w).digests.map (·.gasLimit)).sum : Nat) ⦄ := by
  unfold seq.report_gas_limit
  apply WP.spec_mono (report_gas_limit_loop_spec w 0#i128 0#usize (by simp) (by simp) (by simp [-Nat.cast_list_sum]; omega))
  intro x hx; rw [hx]; simp [workReport, workDigest, Function.comp_def]

theorem fit_or_spec (pre fixed g : I128) (k best : Usize) (h1 : 0 ≤ pre.val) (h2 : 0 ≤ fixed.val)
    (h3 : pre.val + fixed.val < 2 ^ 126) :
    seq.fit_or pre fixed g k best ⦃ x => x = if pre.val + fixed.val ≤ g.val then k else best ⦄ := by
  unfold seq.fit_or
  step as ⟨i, hi⟩
  split <;> rename_i h <;> simp only [WP.spec_ok] <;> split <;> rename_i h' <;> first | rfl | (exfalso; scalar_tac)

theorem getLast_filter_range_succ (P : Nat → Bool) (k : Nat) :
    ((List.range (k + 1)).filter P).getLast?.getD 0 =
      if P k then k else ((List.range k).filter P).getLast?.getD 0 := by
  rw [List.range_succ, List.filter_append]
  by_cases h : P k
  · simp [h]
  · simp [h]

theorem prefixJ_eq (Rr : List JAM.WorkReport) (k : Nat) :
    prefixJ Rr k = ((((Rr.take k).flatMap fun w => w.digests.map (·.gasLimit)).sum : Nat) : Int) := by
  simp [prefixJ, Nat.cast_list_sum, List.map_flatMap, List.map_map, Function.comp_def]

theorem prefixJ_succ (Rr : List JAM.WorkReport) (k : Nat) (hk : k < Rr.length) :
    prefixJ Rr (k + 1) = prefixJ Rr k + ((Rr[k].digests.map (·.gasLimit)).sum : Nat) := by
  simp only [prefixJ_eq, List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton, List.sum_append]
  push_cast; ring

theorem prefixJ_mono (Rr : List JAM.WorkReport) (k : Nat) : prefixJ Rr k ≤ prefixJ Rr Rr.length := by
  simp only [prefixJ_eq, List.take_length]
  have : ((Rr.take k).flatMap fun w => w.digests.map (·.gasLimit)).sum ≤
      (Rr.flatMap fun w => w.digests.map (·.gasLimit)).sum := by
    conv_rhs => rw [← List.take_append_drop k Rr]
    rw [List.flatMap_append, List.sum_append]; omega
  exact_mod_cast this

theorem prefixJ_nonneg (Rr : List JAM.WorkReport) (k : Nat) : 0 ≤ prefixJ Rr k := by
  rw [prefixJ_eq]; positivity

theorem reports_that_fit_loop_spec (r : Slice jam_codec.WorkReport) (fixed g : I128) (hf0 : 0 ≤ fixed.val)
    (hb : fixed.val + prefixJ (r.val.map workReport) r.length < 2 ^ 126) :
    ∀ (best : Usize) (pre : I128) (k : Usize), k.val ≤ r.length →
      best.val = ((List.range k.val).filter fun j =>
        prefixJ (r.val.map workReport) j + fixed.val ≤ g.val).getLast?.getD 0 →
      pre.val = prefixJ (r.val.map workReport) k.val →
      seq.reports_that_fit_loop r fixed g best pre k ⦃ x =>
        x.1.val = ((List.range r.length).filter fun j =>
          prefixJ (r.val.map workReport) j + fixed.val ≤ g.val).getLast?.getD 0 ∧
        x.2.val = prefixJ (r.val.map workReport) r.length ⦄ := by
  intro best pre k hk hbest hpre
  unfold seq.reports_that_fit_loop
  simp only []
  split
  · have hlt : k.val < r.val.length := by scalar_tac
    have hm := prefixJ_mono (r.val.map workReport) k.val
    have hm1 := prefixJ_mono (r.val.map workReport) (k.val + 1)
    have hn := prefixJ_nonneg (r.val.map workReport) k.val
    have hs := prefixJ_succ (r.val.map workReport) k.val (by simpa using hlt)
    simp only [List.length_map] at hm hm1
    step with fit_or_spec pre fixed g k best (by omega) hf0 (by simp only [Slice.length] at hb; omega)
      as ⟨b1, hb1⟩
    step as ⟨w, hw⟩
    have hwr : (r.val.map workReport)[k.val]'(by simpa using hlt) = workReport w := by
      simp [hw]
    rw [hwr] at hs
    have hwd : ((workReport w).digests.map (·.gasLimit)).sum = (w.digests.val.map (·.gas_limit.val)).sum := by
      simp [workReport, workDigest, Function.comp_def]
    step with report_gas_limit_spec w (by simp only [Slice.length] at hb; rw [hwd] at hs; omega) as ⟨i1, hi1⟩
    step as ⟨pre1, hpre1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (reports_that_fit_loop_spec r fixed g hf0 hb b1 pre1 k1 (by scalar_tac) ?_ ?_)
    · intro x hx; exact hx
    · rw [hk1, getLast_filter_range_succ, hb1, ← hpre]
      by_cases h : pre.val + fixed.val ≤ g.val
      · simp [h]
      · simp [h, hbest]
    · rw [hk1, hpre1, hi1, hpre, hs]
  · simp only [WP.spec_ok]
    have : k.val = r.length := by scalar_tac
    rw [← this]; exact ⟨hbest, hpre⟩
termination_by best pre k => r.length - k.val
decreasing_by scalar_decr_tac

theorem reports_that_fit_spec (r : Slice jam_codec.WorkReport) (fixed g : I128) (hf0 : 0 ≤ fixed.val)
    (hb : fixed.val + prefixJ (r.val.map workReport) r.length < 2 ^ 126) (T : List JAM.DeferredTransfer)
    (F : Std.ExtTreeMap Nat Nat) (hfx : fixed.val = fixedJ T F) :
    seq.reports_that_fit r fixed g ⦃ i => i.val = fitJ g.val T (r.val.map workReport) F ⦄ := by
  unfold seq.reports_that_fit
  step with reports_that_fit_loop_spec r fixed g hf0 hb 0#usize 0#i128 0#usize (by simp) (by simp)
    (by simp [prefixJ]) as ⟨best, pre, hbest, hpre⟩
  have hm := prefixJ_nonneg (r.val.map workReport) r.length
  apply WP.spec_mono (fit_or_spec pre fixed g _ best (by omega) hf0 (by omega))
  intro x hx
  rw [hx]
  simp only [fitJ, List.length_map, getLast_filter_range_succ, ← hfx, ← hpre, ← hbest]
  by_cases h : pre.val + fixed.val ≤ g.val
  · simp [h, Slice.length]
  · simp [h]

/-! ## Vectors: services, concatenations -/

theorem push_report_services_loop_spec (w : jam_codec.WorkReport) :
    ∀ (v : alloc.vec.Vec U32) (j : Usize), j.val ≤ w.digests.length →
      v.length + (w.digests.val.length - j.val) ≤ Usize.max →
      seq.push_report_services_loop w v j ⦃ x => x.val = v.val ++ (w.digests.val.drop j.val).map (·.service) ⦄ := by
  intro v j hj hc
  unfold seq.push_report_services_loop
  simp only []
  split
  · have hlt : j.val < w.digests.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    step with alloc.vec.Vec.push_spec v d.service (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (push_report_services_loop_spec w v1 j1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hj1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hj1, hd', hd]; simp only [List.map_cons, List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v j => w.digests.length - j.val
decreasing_by scalar_decr_tac

/-- The services of the first reports' digests. -/
abbrev digestSvcs (r : List jam_codec.WorkReport) : List U32 := r.flatMap fun w => w.digests.val.map (·.service)

theorem round_services_loop0_spec (r : Slice jam_codec.WorkReport) (i : Usize) (hi : i.val ≤ r.length) :
    ∀ (v : alloc.vec.Vec U32) (k : Usize), k.val ≤ i.val →
      v.length + (digestSvcs ((r.val.take i.val).drop k.val)).length ≤ Usize.max →
      seq.round_services_loop0 r i v k ⦃ x => x.val = v.val ++ digestSvcs ((r.val.take i.val).drop k.val) ⦄ := by
  intro v k hk hc
  unfold seq.round_services_loop0
  split
  · have hlt : k.val < (r.val.take i.val).length := by simp; scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    rw [hd] at hc ⊢
    simp only [digestSvcs, List.flatMap_cons, List.length_append] at hc ⊢
    step as ⟨w, hw⟩
    have hw' : (r.val.take i.val)[k.val] = w := by simp [hw]
    rw [hw'] at hc ⊢
    unfold seq.push_report_services
    step with push_report_services_loop_spec w v 0#usize (by simp) (by simp at hc ⊢; omega) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (round_services_loop0_spec r i hi v1 k1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hk1, List.length_append, digestSvcs] at hc ⊢;
          simp at hc ⊢; omega))
    intro x hx; rw [hx, hv1, hk1]; simp [digestSvcs]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by simp; scalar_tac)]; simp
termination_by v k => i.val - k.val
decreasing_by scalar_decr_tac

theorem round_services_loop1_spec (fs : Slice (jam_collections.Entry U32 U64)) :
    ∀ (v : alloc.vec.Vec U32) (j : Usize), j.val ≤ fs.length →
      v.length + (fs.val.length - j.val) ≤ Usize.max →
      seq.round_services_loop1 v fs j ⦃ x => x.val = v.val ++ (fs.val.drop j.val).map (·.key) ⦄ := by
  intro v j hj hc
  unfold seq.round_services_loop1
  simp only []
  split
  · have hlt : j.val < fs.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    step with alloc.vec.Vec.push_spec v d.key (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (round_services_loop1_spec fs v1 j1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hj1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hj1, hd', hd]; simp only [List.map_cons, List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v j => fs.length - j.val
decreasing_by scalar_decr_tac

theorem round_services_spec (r : Slice jam_codec.WorkReport) (i : Usize) (hi : i.val ≤ r.length)
    (f : jam_collections.SortedMap U32 U64) (hf : MapInv u32Nat f)
    (hc : (digestSvcs r.val).length + f.val.length ≤ Usize.max) :
    seq.round_services r i f ⦃ x => x.val.map (·.val) =
      ((r.val.map workReport).take i.val).flatMap (fun w => w.digests.map (·.service)) ++
        (sortedMap u32Nat (·.val) f).keys ⦄ := by
  unfold seq.round_services
  have hle : (digestSvcs (r.val.take i.val)).length ≤ (digestSvcs r.val).length := by
    have := congrArg (fun l => (digestSvcs l).length) (List.take_append_drop i.val r.val)
    simp only [digestSvcs, List.flatMap_append, List.length_append] at this ⊢
    omega
  step with round_services_loop0_spec r i hi (alloc.vec.Vec.new U32) 0#usize (by simp)
    (by simp only [alloc.vec.Vec.length, show (alloc.vec.Vec.new U32).val = [] from rfl, List.length_nil,
      Nat.zero_add, show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero]; omega) as ⟨v, hv⟩
  simp only [jam_collections.SortedMap.as_slice, bind_ok]
  have hfv : (alloc.vec.Vec.deref f).val = f.val := by simp [alloc.vec.Vec.deref]
  have hv' : v.val = digestSvcs (r.val.take i.val) := by
    rw [hv]; simp [alloc.vec.Vec.new]
  apply WP.spec_mono (round_services_loop1_spec _ v 0#usize (by simp)
    (by rw [show (alloc.vec.Vec.deref f).val = f.val from hfv]
        have h1 : v.length = (digestSvcs (r.val.take i.val)).length := by simp [alloc.vec.Vec.length, hv']
        rw [h1]; scalar_tac))
  intro x hx
  have hk : (sortedMap u32Nat (·.val) f).keys = f.val.map (·.key.val) := by
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, sortedMap_toList u32Nat _ f hf]; simp [entry, u32Nat]
  rw [hx, hv', hfv, hk]
  simp only [show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero, List.map_append]
  congr 1
  · rw [← List.map_take, List.flatMap_map]
    simp [digestSvcs, List.map_flatMap, workReport, workDigest, Function.comp_def]
  · simp

theorem concat_xfers_loop0_spec (a : Slice jam_work.DeferredTransfer) :
    ∀ (v : alloc.vec.Vec jam_work.DeferredTransfer) (k : Usize), k.val ≤ a.length →
      v.length + (a.val.length - k.val) ≤ Usize.max →
      seq.concat_xfers_loop0 a v k ⦃ x => x.val = v.val ++ a.val.drop k.val ⦄ := by
  intro v k hk hc
  unfold seq.concat_xfers_loop0
  simp only []
  split
  · have hlt : k.val < a.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    have hcl : jam_work.DeferredTransfer.Insts.CoreCloneClone.clone d = ok d := cloneId_transfer d
    simp only [hcl, bind_ok]
    step with alloc.vec.Vec.push_spec v d (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (concat_xfers_loop0_spec a v1 k1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hk1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hk1, hd', hd]; try simp only [List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v k => a.length - k.val
decreasing_by scalar_decr_tac

theorem concat_xfers_loop1_spec (a : Slice jam_work.DeferredTransfer) :
    ∀ (v : alloc.vec.Vec jam_work.DeferredTransfer) (k : Usize), k.val ≤ a.length →
      v.length + (a.val.length - k.val) ≤ Usize.max →
      seq.concat_xfers_loop1 a v k ⦃ x => x.val = v.val ++ a.val.drop k.val ⦄ := by
  intro v k hk hc
  unfold seq.concat_xfers_loop1
  simp only []
  split
  · have hlt : k.val < a.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    have hcl : jam_work.DeferredTransfer.Insts.CoreCloneClone.clone d = ok d := cloneId_transfer d
    simp only [hcl, bind_ok]
    step with alloc.vec.Vec.push_spec v d (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (concat_xfers_loop1_spec a v1 k1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hk1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hk1, hd', hd]; try simp only [List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v k => a.length - k.val
decreasing_by scalar_decr_tac

theorem concat_xfers_spec (a b : Slice jam_work.DeferredTransfer) (hc : a.length + b.length ≤ Usize.max) :
    seq.concat_xfers a b ⦃ x => x.val = a.val ++ b.val ⦄ := by
  unfold seq.concat_xfers
  step with concat_xfers_loop0_spec a (alloc.vec.Vec.new _) 0#usize (by simp)
    (by have h0 : (alloc.vec.Vec.new jam_work.DeferredTransfer).length = 0 := rfl
        rw [h0]; scalar_tac) as ⟨v, hv⟩
  have hv' : v.val = a.val := by rw [hv]; simp [alloc.vec.Vec.new]
  apply WP.spec_mono (concat_xfers_loop1_spec b v 0#usize (by simp)
    (by have h1 : v.length = a.length := by simp only [alloc.vec.Vec.length, Slice.length]; rw [hv']
        rw [h1, show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero]; exact hc))
  intro x hx; rw [hx, hv', show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero]

/-- A yield $(s, h)$. -/
abbrev YieldT := U32 × Std.Array U8 32#usize

theorem append_yields_loop_spec (b : Slice YieldT) :
    ∀ (v : alloc.vec.Vec YieldT) (k : Usize), k.val ≤ b.length →
      v.length + (b.val.length - k.val) ≤ Usize.max →
      seq.append_yields_loop b v k ⦃ x => x.val = v.val ++ b.val.drop k.val ⦄ := by
  intro v k hk hc
  unfold seq.append_yields_loop
  simp only []
  split
  · have hlt : k.val < b.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    step with alloc.vec.Vec.push_spec v d (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (append_yields_loop_spec b v1 k1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hk1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hk1, hd', hd]; try simp only [List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v k => b.length - k.val
decreasing_by scalar_decr_tac

theorem append_gas_loop_spec (b : Slice (U32 × U64)) :
    ∀ (v : alloc.vec.Vec (U32 × U64)) (k : Usize), k.val ≤ b.length →
      v.length + (b.val.length - k.val) ≤ Usize.max →
      seq.append_gas_loop b v k ⦃ x => x.val = v.val ++ b.val.drop k.val ⦄ := by
  intro v k hk hc
  unfold seq.append_gas_loop
  simp only []
  split
  · have hlt : k.val < b.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    step with alloc.vec.Vec.push_spec v d (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (append_gas_loop_spec b v1 k1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hk1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hk1, hd', hd]; try simp only [List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v k => b.length - k.val
decreasing_by scalar_decr_tac

end Refines.JamAccumulate.SeqR
