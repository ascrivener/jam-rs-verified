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

theorem gas_after_spec (g : I128) (t : Slice jam_work.DeferredTransfer) (u : Slice (U32 × U64))
    (hb : g.val.natAbs + (t.val.map (·.gas.val)).sum + (u.val.map (·.2.val)).sum < 2 ^ 126) :
    seq.gas_after g t u ⦃ x =>
      x.val = g.val + (((t.val.map (·.gas.val)).sum : Nat) : Int) - (((u.val.map (·.2.val)).sum : Nat) : Int) ⦄ := by
  unfold seq.gas_after
  have h0 : ((0#usize : Usize).val) = 0 := rfl
  step with gas_after_loop0_spec t g 0#usize (by simp) (by omega) (by simp only [h0, List.drop_zero]; omega)
    as ⟨x, hx⟩
  simp only [h0, List.drop_zero] at hx
  apply WP.spec_mono (gas_after_loop1_spec u x 0#usize (by simp) (by rw [hx]; omega)
    (by simp only [hx, h0, List.drop_zero]; omega))
  intro y hy; simp only [hy, hx, h0, List.drop_zero]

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

theorem append_xfers_loop_spec (b : Slice jam_work.DeferredTransfer) :
    ∀ (v : alloc.vec.Vec jam_work.DeferredTransfer) (k : Usize), k.val ≤ b.length →
      v.length + (b.val.length - k.val) ≤ Usize.max →
      seq.append_xfers_loop b v k ⦃ x => x.val = v.val ++ b.val.drop k.val ⦄ := by
  intro v k hk hc
  unfold seq.append_xfers_loop
  simp only []
  split
  · have hlt : k.val < b.val.length := by scalar_tac
    have hd := List.drop_eq_getElem_cons hlt
    step as ⟨d, hd'⟩
    have hcl : jam_work.DeferredTransfer.Insts.CoreCloneClone.clone d = ok d := cloneId_transfer d
    simp only [hcl, bind_ok]
    step with alloc.vec.Vec.push_spec v d (by simp only [alloc.vec.Vec.length] at hc; scalar_tac) as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    apply WP.spec_mono (append_xfers_loop_spec b v1 k1 (by scalar_tac)
      (by simp only [alloc.vec.Vec.length, hv1, hk1, List.length_append, List.length_singleton] at hc ⊢;
          scalar_tac))
    intro x hx; rw [hx, hv1, hk1, hd', hd]; try simp only [List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by scalar_tac)]; simp
termination_by v k => b.length - k.val
decreasing_by scalar_decr_tac

theorem append_xfers_spec (a : alloc.vec.Vec jam_work.DeferredTransfer) (b : Slice jam_work.DeferredTransfer)
    (hc : a.length + b.length ≤ Usize.max) :
    seq.append_xfers a b ⦃ x => x.val = a.val ++ b.val ⦄ := by
  unfold seq.append_xfers
  apply WP.spec_mono (append_xfers_loop_spec b a 0#usize (by simp)
    (by rw [show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero]; simpa [Slice.length] using hc))
  intro x hx; rw [hx, show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero]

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

/-! ## Δ+ -/

theorem slice_range_spec {T : Type} (s : Slice T) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b }
      ⦃ x => x.val = (s.val.drop a.val).take (b.val - a.val) ⦄ := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [if_pos ⟨by scalar_tac, by scalar_tac⟩]
  simp [List.slice]

theorem slice_range_spec' {T : Type} (s : Slice T) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s
      ⦃ x => x.val = (s.val.drop a.val).take (b.val - a.val) ⦄ :=
  slice_range_spec s a b h1 h2

theorem fitJ_le (g : Int) (T : List JAM.DeferredTransfer) (Rr : List JAM.WorkReport) (F : Std.ExtTreeMap Nat Nat) :
    fitJ g T Rr F ≤ Rr.length := by
  unfold fitJ
  cases h : ((List.range (Rr.length + 1)).filter fun k => prefixJ Rr k + fixedJ T F ≤ g).getLast? with
  | none => simp
  | some x =>
    have hm := List.mem_of_getLast? h
    simp only [List.mem_filter, List.mem_range] at hm
    simp; omega


theorem partitionXfers_length (s : List Nat) (d : JAM.Accounts) :
    ∀ (t : List JAM.DeferredTransfer) (i : List Nat),
      (JAM.partitionXfers s d t i).1.length + (JAM.partitionXfers s d t i).2.length = t.length
  | [], _ => by simp [JAM.partitionXfers]
  | x :: xs, i => by
    have ih := partitionXfers_length s d xs
    rw [JAM.partitionXfers]
    dsimp only
    split
    all_goals simp only [List.length_cons]
    all_goals first
      | rw [Nat.add_comm _ (_ + 1), Nat.add_right_comm, ih]
      | rw [Nat.add_right_comm, ih]
      | rw [← Nat.add_assoc, ih]
      | rw [ih]

theorem roundSplit_eq (g : Int) (T : List JAM.DeferredTransfer) (Rr : List JAM.WorkReport) (E : JAM.PartialState)
    (F : Std.ExtTreeMap Nat Nat) :
    Spec.Acc.roundSplit g T Rr E F =
      let svcs := ((Rr.take (fitJ g T Rr F)).flatMap fun w => w.digests.map (·.service)) ++ F.keys
      let p := JAM.partitionXfers svcs E.accounts T []
      (fitJ g T Rr F, p.1, p.2, fitJ g T Rr F + p.1.length + F.size) := rfl

/-- **The round loop of Δ+.** From a state with the outputs so far in `bacc`, `uacc`, `tacc` (and `jacc`
    reports accumulated, which is the offset `ofs` into `r`), the loop returns jam-lean's `accSeq` of the
    remaining run, with its outputs appended to the accumulators; the accumulators have room for the
    remaining run's completed rounds (`runOut`). The round's free-gas services are `f` on the first
    round and the empty map `em` after it. -/
private theorem acc_seq_loop_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32)
    (r : Slice jam_codec.WorkReport) (f em : jam_collections.SortedMap U32 U64)
    (hf : MapInv u32Nat f) (hemi : MapInv u32Nat em) (hem : sortedMap u32Nat (·.val) em = ∅) :
    ∀ (n : Nat) (fuel : U128) (inv : I) (g : I128) (tc : alloc.vec.Vec jam_work.DeferredTransfer) (ofs : Usize)
      (e : ctx.PartialState) (first : Bool) (jacc : Usize) (bacc : alloc.vec.Vec YieldT)
      (uacc : alloc.vec.Vec (U32 × U64)) (tacc : alloc.vec.Vec jam_work.DeferredTransfer),
      fuel.val = n → ofs.val ≤ r.length → jacc.val = ofs.val →
      StateInv e →
      Spec.Acc.SeqFits (paramsOf params) (octets32 entropy) slot.val n g.val (tc.val.map transferOf)
        ((r.val.map workReport).drop ofs.val) (partialStateOf e)
        (if first then sortedMap u32Nat (·.val) f else ∅) →
      SeqOK (paramsOf params) (octets32 entropy) slot.val n g.val (tc.val.map transferOf)
        ((r.val.map workReport).drop ofs.val) (partialStateOf e)
        (if first then sortedMap u32Nat (·.val) f else ∅) →
      (let o := Spec.Acc.runOut (paramsOf params) (octets32 entropy) slot.val n g.val (tc.val.map transferOf)
        ((r.val.map workReport).drop ofs.val) (partialStateOf e) (if first then sortedMap u32Nat (·.val) f else ∅)
       bacc.length + o.1 ≤ Usize.max ∧ uacc.length + o.2.1 ≤ Usize.max ∧ tacc.length + o.2.2 ≤ Usize.max) →
      seq.acc_seq_loop invI memI inst inv params entropy slot r f em fuel g tc ofs e first jacc bacc uacc tacc ⦃ x =>
        match x.1 with
        | .Ok (j, e', b, u, td) =>
          ∃ res, JAM.accSeq (paramsOf params) (octets32 entropy) slot.val n g.val (tc.val.map transferOf)
              ((r.val.map workReport).drop ofs.val) (partialStateOf e)
              (if first then sortedMap u32Nat (·.val) f else ∅) = .ok res ∧
            j.val = jacc.val + res.1 ∧ partialStateOf e' = res.2.1 ∧
            b.val.map outputOf = bacc.val.map outputOf ++ res.2.2.1 ∧
            u.val.map gasUseOf = uacc.val.map gasUseOf ++ res.2.2.2.1 ∧
            td.val.map transferOf = tacc.val.map transferOf ++ res.2.2.2.2 ∧
            StateInv e' ∧ res.1 ≤ r.length - ofs.val
        | .Err err =>
          JAM.accSeq (paramsOf params) (octets32 entropy) slot.val n g.val (tc.val.map transferOf)
              ((r.val.map workReport).drop ofs.val) (partialStateOf e)
              (if first then sortedMap u32Nat (·.val) f else ∅) = .error (accErrorOf err) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro fuel inv g tc ofs e first jacc bacc uacc tacc hfu _ _ _ _ _ _
    unfold seq.acc_seq_loop
    have : fuel = 0#u128 := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, JAM.accSeq]
    rfl
  | succ n ih =>
    intro fuel inv g tc ofs e first jacc bacc uacc tacc hfu hofs hj he hfits hseq hacc
    obtain ⟨fc, hfcE, hfc⟩ : ∃ fc : jam_collections.SortedMap U32 U64,
        (if first = true then ok f else ok em : Result _) = ok fc ∧ MapInv u32Nat fc ∧
          sortedMap u32Nat (·.val) fc = (if first then sortedMap u32Nat (·.val) f else ∅) := by
      cases first <;> simp [hf, hemi, hem]
    obtain ⟨hfcI, hfcV⟩ := hfc
    rw [← hfcV] at hfits hseq hacc ⊢
    generalize (if first then sortedMap u32Nat (·.val) f else ∅) = FF at hfcV
    unfold seq.acc_seq_loop
    have hf0 : fuel ≠ 0#u128 := by intro h; rw [h] at hfu; simp at hfu
    simp only [hf0, ↓reduceIte, hfcE, bind_ok]
    simp only [Spec.Acc.SeqFits] at hfits
    simp only [SeqOK] at hseq
    obtain ⟨hsupply, hfits'⟩ := hfits
    obtain ⟨hgas, hvec, -, hround⟩ := hseq
    step with slice_range_spec' r ofs (Slice.len r) (by simpa using hofs) (by simp) as ⟨rc, hrc⟩
    have hrcm : rc.val.map workReport = (r.val.map workReport).drop ofs.val := by
      rw [hrc]; simp [List.map_drop, Slice.length]
    have hrcl : rc.length = r.length - ofs.val := by
      simp only [Slice.length]; rw [hrc]; simp [Slice.length]
    rw [← hrcm] at hgas hvec hround hfits' hacc ⊢
    have hTv : (alloc.vec.Vec.deref tc).val = tc.val := by simp [alloc.vec.Vec.deref]
    rw [← hTv] at hgas hvec hround hfits' hacc hsupply ⊢
    generalize alloc.vec.Vec.deref tc = t at hgas hvec hround hfits' hacc hsupply ⊢
    have hTg : ((t.val.map transferOf).map (·.gas)) = t.val.map (·.gas.val) := by simp [transferOf]
    have hFv := values_sortedMap fc hfcI
    have hFs : (sortedMap u32Nat (·.val) fc).size = fc.val.length :=
      (Outer.mapInv_length_size u32Nat (·.val) fc hfcI).symm
    have hRl : ((rc.val.map workReport).flatMap fun w => w.digests.map (·.gasLimit)).sum =
        (rc.val.flatMap fun w => w.digests.val.map (·.gas_limit.val)).sum := by
      simp [List.flatMap_map, workReport, workDigest, Function.comp_def]
    have hRs : ((rc.val.map workReport).flatMap fun w => w.digests.map (·.service)).length =
        (digestSvcs rc.val).length := by
      simp [digestSvcs, List.flatMap_map, workReport, workDigest, Function.comp_def]
    unfold GasFit at hgas
    rw [hTg, hFv, hRl] at hgas
    rw [hRs, hFs] at hvec
    simp only [List.length_map] at hvec
    step with fixed_gas_spec t fc hfcI (by omega) as ⟨fixed, hfixed⟩
    have hfx0 : 0 ≤ fixed.val := by rw [hfixed]; positivity
    have hpre : prefixJ (rc.val.map workReport) rc.length =
        (((rc.val.flatMap fun w => w.digests.val.map (·.gas_limit.val)).sum : Nat) : Int) := by
      rw [prefixJ_eq, show rc.length = (rc.val.map workReport).length by simp [Slice.length], List.take_length]
      rw [← hRl]
    have hfxv : fixed.val = (((t.val.map (·.gas.val)).sum + (fc.val.map (·.value.val)).sum : Nat) : Int) := by
      rw [hfixed, fixedJ, hTg, hFv]
    step with reports_that_fit_spec rc fixed g hfx0 (by rw [hpre, hfxv]; norm_cast; omega) _ _ hfixed
      as ⟨i, hi⟩
    have hile : i.val ≤ rc.length := by
      have := fitJ_le g.val (t.val.map transferOf) (rc.val.map workReport) (sortedMap u32Nat (·.val) fc)
      rw [hi]; simpa [Slice.length] using this
    step with round_services_spec rc i hile fc hfcI (by omega) as ⟨svcs, hsvcs⟩
    step with Outer.partition_xfers_spec (alloc.vec.Vec.deref svcs) e.accounts he.1.1 t as ⟨bang, q, hbq⟩
    have hsv : (alloc.vec.Vec.deref svcs).val = svcs.val := by simp [alloc.vec.Vec.deref]
    rw [hsv, hsvcs] at hbq
    have hrs := roundSplit_eq g.val (t.val.map transferOf) (rc.val.map workReport) (partialStateOf e)
      (sortedMap u32Nat (·.val) fc)
    simp only [← hi] at hrs
    have hbq' : (bang.val.map transferOf, q.val.map transferOf) = _ := hbq
    rw [Prod.mk.injEq] at hbq'
    clear hbq
    have hbq := hbq'
    have hpl := partitionXfers_length (((rc.val.map workReport).take i.val).flatMap (fun w => w.digests.map (·.service)) ++
      (sortedMap u32Nat (·.val) fc).keys) (accountsOf e.accounts) (t.val.map transferOf) []
    rw [← hbq.1, ← hbq.2] at hpl
    simp only [List.length_map] at hpl
    step as ⟨i2, hi2⟩
    step with sortedMap_len_spec _ u32Nat (·.val) fc hfcI as ⟨i3, hi3⟩
    step as ⟨nn, hnn⟩
    have hbl : (alloc.vec.Vec.len bang).val = bang.val.length := by simp
    have hrs' : Spec.Acc.roundSplit g.val (t.val.map transferOf) (rc.val.map workReport) (partialStateOf e)
        (sortedMap u32Nat (·.val) fc) = (i.val, bang.val.map transferOf, q.val.map transferOf, nn.val) := by
      rw [hrs, show (partialStateOf e).accounts = accountsOf e.accounts from rfl, ← hbq.1, ← hbq.2]
      simp only [hnn, hi2, hi3, hbl, List.length_map, Prod.mk.injEq, true_and]
    rw [hrs'] at hround hfits'
    simp only [] at hround hfits'
    rw [Spec.Acc.accSeq_succ_eq, hrs']
    rw [Spec.Acc.runOut, hrs'] at hacc
    simp only [] at hacc ⊢
    split
    · rename_i hz
      have hz' : nn.val = 0 := by rw [hz]; rfl
      simp only [WP.spec_ok, hz', ↓reduceIte]
      exact ⟨_, rfl, by simp, rfl, by simp, by simp, by simp, he, by simp⟩
    · rename_i hz
      have hz' : nn.val ≠ 0 := by intro h; apply hz; scalar_tac
      simp only [hz', ↓reduceIte, false_or] at hround hfits' hacc ⊢
      obtain ⟨hrok, hrest⟩ := hround
      have hbv : (alloc.vec.Vec.deref bang).val = bang.val := by simp [alloc.vec.Vec.deref]
      have hsup : Spec.Acc.supply (accountsOf e.accounts) ((alloc.vec.Vec.deref bang).val.map transferOf) <
          2 ^ 64 := by
        have := Spec.Acc.supply_tBang_le g.val (t.val.map transferOf) (rc.val.map workReport) (partialStateOf e)
          (sortedMap u32Nat (·.val) fc)
        rw [hrs'] at this
        rw [hbv]; exact lt_of_le_of_lt this hsupply
      step with slice_range_spec' rc 0#usize i (by simp) hile as ⟨s2, hs2⟩
      have hs2' : s2.val.map workReport = (rc.val.map workReport).take i.val := by
        rw [hs2]; simp [List.map_take]
      step with AccPar.acc_par_spec invI memI inst R hinv hok hH h64 inv params entropy slot e
        (alloc.vec.Vec.deref bang) s2 fc he hfcI hsup (by rw [hbv, hs2']; exact hrok) as ⟨res1, inv1, hres1⟩
      rw [hbv, hs2'] at hres1
      cases res1 with
      | Err err =>
        simp only [WP.spec_ok]
        rw [hres1]; rfl
      | Ok x =>
        obtain ⟨eS, tS, bS, uS⟩ := x
        obtain ⟨hpar, heS⟩ := hres1
        rw [hpar] at hrest hfits' hacc
        simp only [] at hrest hfits' hacc
        obtain ⟨hg2, hql, hseq'⟩ := hrest
        simp only []
        have htg : ((tS.val.map transferOf).map (·.gas)) = tS.val.map (·.gas.val) := by simp [transferOf]
        have hug : ((uS.val.map gasUseOf).map (·.2)) = uS.val.map (·.2.val) := by simp [gasUseOf]
        have htv : (alloc.vec.Vec.deref tS).val = tS.val := by simp [alloc.vec.Vec.deref]
        have huv : (alloc.vec.Vec.deref uS).val = uS.val := by simp [alloc.vec.Vec.deref]
        have hqv : (alloc.vec.Vec.deref q).val = q.val := by simp [alloc.vec.Vec.deref]
        have hbSv : (alloc.vec.Vec.deref bS).val = bS.val := by simp [alloc.vec.Vec.deref]
        rw [htg, hug] at hg2 hseq' hfits' hacc
        simp only [List.length_map] at hacc
        obtain ⟨ha1, ha2, ha3⟩ := hacc
        step with gas_after_spec g (alloc.vec.Vec.deref tS) (alloc.vec.Vec.deref uS)
          (by rw [htv, huv]; omega) as ⟨gS, hgS⟩
        rw [htv, huv] at hgS
        step with concat_xfers_spec (alloc.vec.Vec.deref q) (alloc.vec.Vec.deref tS)
          (by simp only [Slice.length, hqv, htv]; simp at hql; omega) as ⟨tn, htn⟩
        rw [hqv, htv] at htn
        unfold seq.append_yields
        step with append_yields_loop_spec (alloc.vec.Vec.deref bS) bacc 0#usize (by simp)
          (by rw [hbSv, show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero]
              simp only [alloc.vec.Vec.length] at ha1 ⊢; omega) as ⟨ba, hba⟩
        unfold seq.append_gas
        step with append_gas_loop_spec (alloc.vec.Vec.deref uS) uacc 0#usize (by simp)
          (by rw [huv, show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero]
              simp only [alloc.vec.Vec.length] at ha2 ⊢; omega) as ⟨ua, hua⟩
        step with append_xfers_spec tacc (alloc.vec.Vec.deref bang)
          (by simp only [Slice.length, hbv]; simp only [alloc.vec.Vec.length] at ha3 ⊢; omega) as ⟨ta, hta⟩
        simp only [hbSv, huv, show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero] at hba hua
        rw [hbv] at hta
        have hir : ofs.val + i.val ≤ r.length := by rw [hrcl] at hile; omega
        step as ⟨j1, hj1⟩
        step as ⟨o1, ho1⟩
        step as ⟨fu1, hfu1⟩
        have hfu1' : fu1.val = n := by scalar_tac
        have hdrop : (r.val.map workReport).drop o1.val = (rc.val.map workReport).drop i.val := by
          rw [hrcm, List.drop_drop, ho1, Nat.add_comm]
        have htn' : tn.val.map transferOf = q.val.map transferOf ++ tS.val.map transferOf := by
          simp [htn]
        have hif : (if false = true then sortedMap u32Nat (·.val) f else ∅) = (∅ : Std.ExtTreeMap Nat Nat) := rfl
        have hseq'' := hseq'
        rw [← hgS, ← htn', ← hdrop] at hseq'' hfits'
        apply WP.spec_mono (ih fu1 inv1 gS tn o1 eS false j1 ba ua ta hfu1' (by omega) (by omega) heS
          (by rw [hif]; exact hfits') (by rw [hif]; exact hseq'')
          (by
            simp only [hif, hgS, htn', hdrop]
            simp only [hba, hua, hta, alloc.vec.Vec.length, List.length_append, List.length_map] at ha1 ha2 ha3 ⊢
            refine ⟨?_, ?_, ?_⟩ <;> omega))
        intro x hx
        rw [hif, hdrop, hgS, htn'] at hx
        rcases x with ⟨res2, inv2⟩
        simp only [hpar, Bind.bind, Except.bind, htg, hug]
        cases res2 with
        | Err a =>
          simp only [] at hx ⊢
          rw [hx]
        | Ok x1 =>
          obtain ⟨j, e2, b, u, td⟩ := x1
          obtain ⟨res, hres, hjr, her, hbr, hur, htr, he2, hrl⟩ := hx
          simp only [] at hres ⊢
          rw [hres]
          refine ⟨_, rfl, ?_, her, ?_, ?_, ?_, he2, ?_⟩
          · simp only []; rw [hjr, hj1]; omega
          · rw [hbr, hba]; simp
          · rw [hur, hua]; simp
          · rw [htr, hta]; simp
          · simp only []; rw [ho1] at hrl; rw [hrcl] at hile; omega

/-- **Δ+ refines jam-lean's `accSeq`.** Given the invoker, memory and hasher refinements, the state and
    free-gas invariants, `SeqFits` (every round's supply below $2^{64}$) and `SeqOK` on jam-lean's run,
    `acc_seq` returns jam-lean's `accSeq` result through the bridges (and accumulates at most `r`'s
    reports), or the same error. The post-state satisfies `StateInv`. The Rust is a loop over the rounds
    (`acc_seq_loop_spec`); `SeqOK`'s output condition (`runOut`) gives its accumulators room. -/
theorem acc_seq_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (R : M → PVM.Memory → Prop)
    (hinv : InvokeRefinesInv invI R) (hok : MemOK memI R) (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (params : jam_work.Params) (entropy : Std.Array U8 32#usize) (slot : U32) :
    ∀ (fuel : U128) (inv : I) (g : I128) (t : Slice jam_work.DeferredTransfer) (r : Slice jam_codec.WorkReport)
      (e : ctx.PartialState) (f : jam_collections.SortedMap U32 U64),
      StateInv e → MapInv u32Nat f →
      Spec.Acc.SeqFits (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
        (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) →
      SeqOK (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
        (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) →
      seq.acc_seq invI memI inst inv params entropy slot fuel g t r e f ⦃ x =>
        match x.1 with
        | .Ok (j, e', b, u, td) =>
          JAM.accSeq (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
              (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) =
            .ok (j.val, partialStateOf e', b.val.map outputOf, u.val.map gasUseOf, td.val.map transferOf) ∧
          StateInv e' ∧ j.val ≤ r.length
        | .Err err =>
          JAM.accSeq (paramsOf params) (octets32 entropy) slot.val fuel.val g.val (t.val.map transferOf)
              (r.val.map workReport) (partialStateOf e) (sortedMap u32Nat (·.val) f) = .error (accErrorOf err) ⦄ := by
  intro fuel inv g t r e f he hf hfits hseq
  unfold seq.acc_seq
  step with sortedMap_empty_spec _ u32Nat (fun x : U64 => x.val) as ⟨em, hem, hemi⟩
  step with append_xfers_spec (alloc.vec.Vec.new _) t
    (by have h0 : (alloc.vec.Vec.new jam_work.DeferredTransfer).length = 0 := rfl
        rw [h0]; scalar_tac) as ⟨tc, htc⟩
  have htc' : tc.val = t.val := by rw [htc]; simp [alloc.vec.Vec.new]
  have hacc :
      let o := Spec.Acc.runOut (paramsOf params) (octets32 entropy) slot.val fuel.val g.val
          (tc.val.map transferOf) ((r.val.map workReport).drop (0#usize : Usize).val) (partialStateOf e)
          (if true then sortedMap u32Nat (·.val) f else ∅)
      (alloc.vec.Vec.new YieldT).length + o.1 ≤ Usize.max ∧
        (alloc.vec.Vec.new (U32 × U64)).length + o.2.1 ≤ Usize.max ∧
        (alloc.vec.Vec.new jam_work.DeferredTransfer).length + o.2.2 ≤ Usize.max := by
    simp only [htc', show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero, ite_true]
    have hl : ∀ {α : Type}, (alloc.vec.Vec.new α).length = 0 := fun {_} => rfl
    simp only [hl, Nat.zero_add]
    obtain ⟨k, hk⟩ : ∃ k, fuel.val = k := ⟨_, rfl⟩
    rw [hk] at hseq ⊢
    cases k with
    | zero => simp [Spec.Acc.runOut]
    | succ k => simp only [SeqOK] at hseq; exact hseq.2.2.1
  apply WP.spec_mono (acc_seq_loop_spec invI memI inst R hinv hok hH h64 params entropy slot r f em hf hemi hem
    fuel.val fuel inv g tc 0#usize e true 0#usize (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    rfl (by simp) rfl he
    (by simpa [htc', show ((0#usize : Usize).val) = 0 from rfl] using hfits)
    (by simpa [htc', show ((0#usize : Usize).val) = 0 from rfl] using hseq) hacc)
  intro x hx
  rcases x with ⟨res2, inv2⟩
  simp only [htc', show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero, ite_true] at hx ⊢
  cases res2 with
  | Err a => exact hx
  | Ok x1 =>
    obtain ⟨j, e2, b, u, td⟩ := x1
    obtain ⟨res, hres, hjr, her, hbr, hur, htr, he2, hrl⟩ := hx
    have hnv : ∀ {α : Type}, (alloc.vec.Vec.new α).val = [] := fun {_} => by simp [alloc.vec.Vec.new]
    simp only [hnv, List.map_nil, List.nil_append, Nat.zero_add] at hjr hbr hur htr hrl ⊢
    refine ⟨?_, he2, ?_⟩
    · rw [hres, hjr, her, hbr, hur, htr]
    · rw [hjr]; simpa [Slice.length] using hrl

end Refines.JamAccumulate.SeqR
