import Generated.JamReports.Funs
import Bridge.JamReports
import Refines.JamCodec
import Spec.Reports

/-! # Reports (`crates/jam-reports`): the conditions on one work report and its anchor -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Refines.JamCodec

theorem usize_max_le : Usize.max ≤ 2 ^ 64 - 1 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem u128_max_eq : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]

/-- A Rust unit result as jam-lean's. -/
def unitResult : core.result.Result Unit ReportsError → Except JAM.ReportsError Unit
  | .Ok _ => .ok ()
  | .Err e => .error (reportsError e)

/-- $L(d_l)$ of a Rust digest, through the bridge. -/
def rsize (d : jam_codec.WorkDigest) : Nat := JAM.resultSize (workResult d.result)

theorem rsize_le (d : jam_codec.WorkDigest) : rsize d ≤ Usize.max := by
  unfold rsize
  rcases d.result with o | e
  · simp only [workResult, Spec.Reports.resultSize_ok, vblob_size]; have := o.property; scalar_tac
  · simp [workResult, Spec.Reports.resultSize_err]

@[step] theorem result_size_spec (r : jam_codec.WorkResult) :
    checks.result_size r ⦃ x => x.val = JAM.resultSize (workResult r) ⦄ := by
  unfold checks.result_size
  rcases r with o | e
  · simp only [workResult, Spec.Reports.resultSize_ok, vblob_size, WP.spec_ok]
    simp [UScalar.cast_val_eq, alloc.vec.Vec.len]
    have := o.property; have := usize_max_le
    omega
  · simp [workResult, Spec.Reports.resultSize_err]

theorem sum_le_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat) (h : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp); have := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.succ_mul]; omega

theorem results_size_loop_spec (ds : Slice jam_codec.WorkDigest) (s : U128) (j : Usize)
    (hj : j.val ≤ ds.length) (hs : s.val ≤ j.val * Usize.max) :
    checks.results_size_loop ds s j ⦃ x => x.val = s.val + ((ds.val.drop j.val).map rsize).sum ⦄ := by
  unfold checks.results_size_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨wd, hwd⟩
    step as ⟨i1, hi1⟩
    have hle : i1.val ≤ Usize.max := by rw [hi1]; exact rsize_le wd
    have hm := usize_max_le
    have hl : ds.length ≤ Usize.max := ds.property
    have hb : (j.val + 1) * Usize.max ≤ Usize.max * Usize.max :=
      Nat.mul_le_mul_right _ (by scalar_tac)
    have hmm : Usize.max * Usize.max ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hm hm
    have hadd : s.val + i1.val ≤ U128.max := by rw [u128_max_eq]; rw [Nat.succ_mul] at hb; omega
    step as ⟨s1, hs1⟩
    step as ⟨j1, hj1⟩
    step with results_size_loop_spec ds s1 j1 (by scalar_tac)
      (by rw [hs1, hj1, Nat.succ_mul]; omega) as ⟨r, hr⟩
    rw [hr, hs1, hj1, List.drop_eq_getElem_cons (i := j.val) (by scalar_tac)]
    simp only [List.map_cons, List.sum_cons, hi1, hwd, rsize]
    omega
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
termination_by ds.length - j.val
decreasing_by scalar_decr_tac

/-- The input term $z + i \cdot \mathsf{W}_F$ of a Rust digest. -/
def inputTerm (d : jam_codec.WorkDigest) : Nat := d.extrinsic_size.val + d.import_count.val * 4488

/-- The sum of `f` over the digests from `j` on. -/
def dsum (f : jam_codec.WorkDigest → Nat) (ds : List jam_codec.WorkDigest) (j : Nat) : Nat :=
  ((ds.drop j).map f).sum

theorem dsum_step (f : jam_codec.WorkDigest → Nat) (ds : List jam_codec.WorkDigest) (j : Nat)
    (h : j < ds.length) : dsum f ds j = f ds[j] + dsum f ds (j + 1) := by
  simp only [dsum, List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons]

theorem dsum_end (f : jam_codec.WorkDigest → Nat) (ds : List jam_codec.WorkDigest) (j : Nat)
    (h : ds.length ≤ j) : dsum f ds j = 0 := by
  simp [dsum, List.drop_eq_nil_of_le h]

theorem u64_lt (x : U64) : x.val < 2 ^ 64 := by have := x.hmax; simp at *; omega

theorem sums_loop_spec (ds : Slice jam_codec.WorkDigest) (a b c d e g : U128) (j : Usize)
    (hlen : ds.length < 2 ^ 32) (hj : j.val ≤ ds.length)
    (ha : a.val ≤ j.val * 2 ^ 77) (hb : b.val ≤ j.val * 2 ^ 77) (hc : c.val ≤ j.val * 2 ^ 77)
    (hd : d.val ≤ j.val * 2 ^ 77) (he : e.val ≤ j.val * 2 ^ 77) (hg : g.val ≤ j.val * 2 ^ 77) :
    checks.sums_loop ds a b c d e g j ⦃ r =>
      r.1.val = a.val + dsum (·.gas_used.val) ds.val j.val ∧
      r.2.1.val = b.val + dsum (·.import_count.val) ds.val j.val ∧
      r.2.2.1.val = c.val + dsum (·.export_count.val) ds.val j.val ∧
      r.2.2.2.1.val = d.val + dsum (·.extrinsic_count.val) ds.val j.val ∧
      r.2.2.2.2.1.val = e.val + dsum inputTerm ds.val j.val ∧
      r.2.2.2.2.2.val = g.val + dsum (·.gas_limit.val) ds.val j.val ⦄ := by
  unfold checks.sums_loop
  dsimp only
  split
  · rename_i hlt
    have hj1 : (j.val + 1) * 2 ^ 77 ≤ 2 ^ 109 := by
      have : j.val + 1 ≤ 2 ^ 32 := by scalar_tac
      calc (j.val + 1) * 2 ^ 77 ≤ 2 ^ 32 * 2 ^ 77 := Nat.mul_le_mul_right _ this
        _ = 2 ^ 109 := by norm_num
    have hm := u128_max_eq
    step as ⟨w, hw⟩
    have h1 := u64_lt w.gas_used; have h2 := u64_lt w.import_count; have h3 := u64_lt w.export_count
    have h4 := u64_lt w.extrinsic_count; have h5 := u64_lt w.extrinsic_size
    have h6 := u64_lt w.gas_limit
    simp only [checks.SEGMENT_FOOTPRINT]
    step*
    have cv : ∀ x : U64, (UScalar.cast .U128 x).val = x.val := by
      intro x; have := u64_lt x; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
    have hl : j.val < ds.val.length := by scalar_tac
    simp only [r_post, r_post1, r_post2, r_post3, r_post4, r_post5, i8_post, i10_post, i12_post,
      i14_post, i19_post, i21_post, i18_post, i17_post, i7_post, i9_post, i11_post, i13_post, i15_post,
      i16_post, i20_post, cv, j1_post, dsum_step _ _ _ hl, ← hw, inputTerm]
    omega
  · simp only [WP.spec_ok]
    simp only [dsum_end _ _ _ (by scalar_tac : ds.val.length ≤ j.val)]
    simp
termination_by ds.length - j.val
decreasing_by scalar_decr_tac

theorem dsum_le (f : jam_codec.WorkDigest → Nat) (ds : List jam_codec.WorkDigest) (B : Nat)
    (h : ∀ d, f d ≤ B) : dsum f ds 0 ≤ ds.length * B := by
  have := sum_le_mul ds f B (fun d _ => h d); simpa [dsum] using this

@[step] theorem sums_spec (ds : Slice jam_codec.WorkDigest) (hlen : ds.length < 2 ^ 32) :
    checks.sums ds ⦃ s =>
      s.gas_used.val = dsum (·.gas_used.val) ds.val 0 ∧
      s.imports.val = dsum (·.import_count.val) ds.val 0 ∧
      s.exports.val = dsum (·.export_count.val) ds.val 0 ∧
      s.xts.val = dsum (·.extrinsic_count.val) ds.val 0 ∧
      s.input.val = dsum inputTerm ds.val 0 ∧
      s.gas_limit.val = dsum (·.gas_limit.val) ds.val 0 ⦄ := by
  unfold checks.sums
  step with sums_loop_spec ds 0#u128 0#u128 0#u128 0#u128 0#u128 0#u128 0#usize hlen (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) as ⟨r, h1, h2, h3, h4, h5, h6⟩
  simp_all

theorem hashDict_size (v : alloc.vec.Vec jam_codec.HashPair)
    (h : (v.val.map hashPair).Pairwise (fun a b => compare a.1 b.1 = .lt)) :
    (hashDict v).size = v.val.length := by
  unfold hashDict
  rw [Std.ExtTreeMap.size_ofList (h.imp (fun hab => by simp [hab])), List.length_map]

theorem hashSet_size (v : alloc.vec.Vec (Std.Array Std.U8 32#usize))
    (h : (v.val.map hashList).Pairwise (fun a b => compare a b = .lt)) :
    (hashSet v).size = v.val.length := by
  unfold hashSet
  rw [Std.ExtTreeSet.size_ofList (h.imp (fun hab => by simp [hab])), List.length_map]

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by have := x.hmax; simp at *; omega

@[step] theorem results_size_spec (ds : Slice jam_codec.WorkDigest) :
    checks.results_size ds ⦃ x => x.val = dsum rsize ds.val 0 ⦄ := by
  unfold checks.results_size
  step with results_size_loop_spec ds 0#u128 0#usize (by simp) (by simp) as ⟨x, hx⟩
  simp [hx, dsum]

theorem vec_length {α : Type} (v : alloc.vec.Vec α) : v.length = v.val.length := rfl
theorem slice_length {α : Type} (v : Slice α) : v.length = v.val.length := rfl

@[simp] theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

@[simp] theorem cast_u128_usize (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have h1 : x.val ≤ Usize.max := by scalar_tac
  have := usize_max_le
  show x.val < 2 ^ 128
  omega

@[simp] theorem cast_u128_u32 (x : U32) : (UScalar.cast .U128 x).val = x.val := by
  have := u32_lt x; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega

@[simp] theorem cast_u128_u64 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have := u64_lt x; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega

@[simp] theorem cast_u128_u16 (x : U16) : (UScalar.cast .U128 x).val = x.val := by
  have := x.hmax; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; simp at *; omega

@[simp] theorem cast_usize_u32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have := u32_lt x; rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega

/-- **The conditions on a work report alone** (jam-lean `checkReportShape`). -/
@[step] theorem check_report_shape_spec (params : jam_work.Params) (r : jam_codec.WorkReport)
    (hs : ReportSorted r) :
    checks.check_report_shape params r ⦃ x =>
      unitResult x = JAM.checkReportShape (paramsOf params) (workReport r) ⦄ := by
  rw [Spec.Reports.checkReportShape_eq]
  have e2 : (workReport r).segmentRootLookup.size = r.segment_root_lookup.val.length :=
    hashDict_size _ hs.2
  have e3 : (workReport r).context.prerequisites.size = r.context.prerequisites.val.length :=
    hashSet_size _ hs.1
  have e5 : ((workReport r).digests.map (JAM.resultSize ·.result)).sum = dsum rsize r.digests.val 0 := by
    simp [workReport, dsum, workDigest, Function.comp_def]; rfl
  simp only [e2, e3, e5]
  simp only [workReport, paramsOf, List.length_map, vblob_size]
  unfold checks.check_report_shape
  simp only [jam_codec.HashDict.as_slice, jam_codec.HashSet.as_slice]
  have hm := usize_max_le
  have hd := dsum_le rsize r.digests.val Usize.max rsize_le
  have hl1 := r.digests.property; have hl2 := r.auth_trace.property
  have hl3 := r.segment_root_lookup.property; have hl4 := r.context.prerequisites.property
  have hmm : Usize.max * Usize.max ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hm hm
  have hlm : r.digests.val.length * Usize.max ≤ Usize.max * Usize.max := Nat.mul_le_mul_right _ hl1
  step*
  all_goals subst_vars
  all_goals simp only [cast_u128_usize, cast_u128_u32, cast_usize_u32, alloc.vec.Vec.len_val, Slice.len_val, UScalar.lt_equiv, UScalar.le_equiv, gt_iff_lt,
    deref_val, u128_max_eq, unitResult, reportsError, vec_length, slice_length] at *
  all_goals first
    | scalar_tac
    | (split_ifs <;> first | rfl | (exfalso; scalar_tac))

theorem inputTerm_eq : inputTerm = fun d => d.extrinsic_size.val + d.import_count.val * 4488 := rfl
theorem bundle_val : (13904950#u32 : U32).val = 13904950 := rfl

theorem digests_sum (r : jam_codec.WorkReport) (f : JAM.WorkDigest → Nat) :
    ((workReport r).digests.map f).sum = dsum (fun d => f (workDigest d)) r.digests.val 0 := by
  simp [workReport, dsum, Function.comp_def]

/-- **The work-package limits on a work report** (jam-lean `checkReportLoad`), for a report whose
    digest count is within $\mathsf{I}$ (`checkReportShape` has passed). -/
@[step] theorem check_report_load_spec (params : jam_work.Params) (r : jam_codec.WorkReport)
    (hn : r.digests.val.length ≤ params.max_package_items.val) :
    checks.check_report_load params r ⦃ x =>
      unitResult x = JAM.checkReportLoad (paramsOf params) (workReport r) ⦄ := by
  rw [Spec.Reports.checkReportLoad_eq, Spec.Reports.segmentfootprint_eq, Spec.Reports.maxbundlesize_eq]
  have g1 := digests_sum r (·.gasUsed)
  have g2 := digests_sum r (·.importCount)
  have g3 := digests_sum r (·.exportCount)
  have g4 := digests_sum r (·.extrinsicCount)
  have g5 := digests_sum r (fun d => d.extrinsicSize + d.importCount * 4488)
  have p1 : (paramsOf params).packageRefGas = params.package_ref_gas.val := rfl
  have p2 : (paramsOf params).maxPackageImports = params.max_package_imports.val := rfl
  have p3 : (paramsOf params).maxPackageExports = params.max_package_exports.val := rfl
  have p4 : (paramsOf params).maxPackageXts = params.max_package_xts.val := rfl
  have p5 : (paramsOf params).maxInputSize = params.max_input_size.val := rfl
  have p6 : (paramsOf params).packageAuthGas = params.package_auth_gas.val := rfl
  have w1 : (workReport r).spec.segmentCount = r.spec.segment_count.val := rfl
  have w2 : (workReport r).spec.bundleLength = r.spec.bundle_length.val := rfl
  have w3 : (workReport r).authGasUsed = r.auth_gas_used.val := rfl
  simp only [workDigest] at g1 g2 g3 g4 g5
  have hlen : (alloc.vec.Vec.deref r.digests).length < 2 ^ 32 := by
    have := u32_lt params.max_package_items; simp only [slice_length, deref_val]; omega
  unfold checks.check_report_load
  step*
  all_goals simp only [cast_u128_u32, cast_u128_u64, cast_u128_u16, UScalar.lt_equiv, gt_iff_lt,
    unitResult, reportsError, checks.MAX_BUNDLE_SIZE, bne_iff_ne, ne_eq, UScalar.eq_equiv, bundle_val,
    deref_val, inputTerm_eq] at *
  all_goals (repeat (first
    | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))

theorem hash_eq_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32)
    (hpre : ∀ j (hj : j < i.val), a.val[j]'(by scalar_tac) = b.val[j]'(by scalar_tac)) :
    checks.hash_eq_loop a b i ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold checks.hash_eq_loop
  split
  · step*
  · simp only [WP.spec_ok, true_iff]
    have hi' : i.val = 32 := by scalar_tac
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj _
    exact hpre j (by simp at hj; omega)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem hash_eq_spec (a b : Std.Array U8 32#usize) :
    checks.hash_eq a b ⦃ r => r = (hashList a == hashList b) ⦄ := by
  unfold checks.hash_eq
  have := hash_eq_loop_spec a b 0#usize (by simp) (fun j hj => by simp at hj)
  apply WP.spec_mono this
  intro r hr
  rw [Bool.eq_iff_iff, hr, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, fun h => hashList_injective h⟩

theorem ablob32_toList (a : Std.Array U8 32#usize) : (ablob a).toList = hashList a := rfl

theorem octets32_eq (a : Std.Array U8 32#usize) : Bridge.JamCollections.octets32 a = hashList a := by
  simp [Bridge.JamCollections.octets32, hashList]

/-- The four flags of one recent block against an anchor, through the bridges. -/
def flags (y : JAM.RecentBlock) (x : JAM.RefineContext) : Bool × Bool × Bool × Bool :=
  let f := y.headerHash == x.anchorHash.toList
  (f, f && y.stateRoot == x.anchorStateRoot.toList, f && y.accRoot == x.anchorAccOutLog.toList,
    f && (y.stateRoot == x.anchorStateRoot.toList && y.accRoot == x.anchorAccOutLog.toList &&
      y.slot == x.anchorSlot))

@[step] theorem anchor_flags_spec (y : jam_codec.RecentBlock) (x : jam_codec.RefineContext) :
    checks.anchor_flags y x ⦃ r => r = flags (recentBlock y) (refineContext x) ⦄ := by
  unfold checks.anchor_flags
  simp only [flags, recentBlock, refineContext, octets32_eq, ablob32_toList]
  step as ⟨b, hb⟩
  split
  · rename_i hb1
    step as ⟨s1, hs1⟩
    step as ⟨a1, ha1⟩
    rw [hb1] at hb
    simp only [← hb, Bool.true_and, ← hs1, ← ha1]
    have hsl : (decide (y.slot = x.anchor_slot)) = (y.slot.val == x.anchor_slot.val) := by
      rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
    split
    · split <;> simp_all
    · simp_all
  · rename_i hb1
    simp only [Bool.not_eq_true] at hb1
    rw [hb1] at hb
    simp only [← hb, Bool.false_and, WP.spec_ok]

/-- The flags of the recent blocks from `j` on. -/
def flagsFrom (recent : List jam_codec.RecentBlock) (x : jam_codec.RefineContext) (j : Nat) :
    List (Bool × Bool × Bool × Bool) :=
  (recent.drop j).map fun y => flags (recentBlock y) (refineContext x)

theorem check_anchor_loop_spec (recent : Slice jam_codec.RecentBlock) (x : jam_codec.RefineContext)
    (found state acc all : Bool) (j : Usize) (hj : j.val ≤ recent.length) :
    checks.check_anchor_loop recent x found state acc all j ⦃ r =>
      r = (found || (flagsFrom recent.val x j.val).any (·.1),
           state || (flagsFrom recent.val x j.val).any (·.2.1),
           acc || (flagsFrom recent.val x j.val).any (·.2.2.1),
           all || (flagsFrom recent.val x j.val).any (·.2.2.2)) ⦄ := by
  unfold checks.check_anchor_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨rb, hrb⟩
    apply Aeneas.Std.WP.spec_bind (anchor_flags_spec rb x)
    intro fl hfl
    obtain ⟨f, s1, a, l⟩ := fl
    have e : ∀ (c d : Bool), (if c then ok true else ok d : Result Bool) = ok (c || d) := by
      intro c d; cases c <;> rfl
    simp only [e]
    step as ⟨j1, hj1⟩
    step with check_anchor_loop_spec recent x _ _ _ _ j1 (by scalar_tac) as ⟨r, hr⟩
    rw [hr, hj1]
    have hd : flagsFrom recent.val x j.val =
        flags (recentBlock rb) (refineContext x) :: flagsFrom recent.val x (j.val + 1) := by
      simp only [flagsFrom, List.drop_eq_getElem_cons (l := recent.val) (i := j.val) (by scalar_tac),
        List.map_cons, hrb]
    rw [hd, ← hfl]
    simp [Bool.or_assoc]
  · simp only [WP.spec_ok]
    have : flagsFrom recent.val x j.val = [] := by
      simp only [flagsFrom, List.drop_eq_nil_of_le (by scalar_tac : recent.val.length ≤ j.val), List.map_nil]
    simp [this]
termination_by recent.length - j.val
decreasing_by scalar_decr_tac

theorem isEmpty_filter {α : Type} (l : List α) (p : α → Bool) : (l.filter p).isEmpty = !(l.any p) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem any_filter' {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).any q = l.any (fun a => p a && q a) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- **The anchor condition** (jam-lean `checkAnchor`). -/
@[step] theorem check_anchor_spec (recent : Slice jam_codec.RecentBlock) (x : jam_codec.RefineContext) :
    checks.check_anchor recent x ⦃ r =>
      unitResult r = JAM.checkAnchor (recent.val.map recentBlock) (refineContext x) ⦄ := by
  rw [Spec.Reports.checkAnchor_eq]
  unfold checks.check_anchor
  apply Aeneas.Std.WP.spec_bind (check_anchor_loop_spec recent x false false false false 0#usize (by simp))
  intro r hr
  rw [hr]
  have h0 : (0#usize : Usize).val = 0 := rfl
  simp only [Bool.false_or, flagsFrom, flags, h0, List.drop_zero, List.any_map,
    Function.comp_def, isEmpty_filter, any_filter']
  generalize (recent.val.any fun y => (recentBlock y).headerHash == (refineContext x).anchorHash.toList) = A
  generalize (recent.val.any fun y => (recentBlock y).headerHash == (refineContext x).anchorHash.toList &&
    (recentBlock y).stateRoot == (refineContext x).anchorStateRoot.toList) = B
  generalize (recent.val.any fun y => (recentBlock y).headerHash == (refineContext x).anchorHash.toList &&
    (recentBlock y).accRoot == (refineContext x).anchorAccOutLog.toList) = C
  generalize (recent.val.any fun y => (recentBlock y).headerHash == (refineContext x).anchorHash.toList &&
    ((recentBlock y).stateRoot == (refineContext x).anchorStateRoot.toList &&
      (recentBlock y).accRoot == (refineContext x).anchorAccOutLog.toList &&
      (recentBlock y).slot == (refineContext x).anchorSlot)) = D
  cases A <;> cases B <;> cases C <;> cases D <;> simp [unitResult, reportsError]

end Refines.JamReports
