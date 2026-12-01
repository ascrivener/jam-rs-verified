import Refines.JamReports.Main

/-! # Reports (`crates/jam-reports`): the size of a report that passes `checkReportShape`

`hfit` (a report's encoding fits in a `usize`) is a hypothesis of the assurances theorem for every
report in ρ. Every report in ρ entered through the guarantees transition, whose shape check bounds
the encoding: `encode_length_of_shape` gives the explicit bound `reportBound`, and
`guarantees_rhoInv` concludes that ρ′ satisfies `RhoInv` whenever ρ does and the bound fits. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Bridge.Account Bridge.JamCollections Refines.JamCodec
  Refines.JamCollections

/-- The bound on a checked report's encoding: $438 + 64\mathsf{J} + \mathsf{W}_R + 139\mathsf{I}$
    (fixed fields and length prefixes, 64 octets per dependency, the trace and outputs, and at most
    139 octets per digest besides its output). -/
def reportBound (p : JAM.Params) : Nat := 438 + 64 * p.maxReportDeps + p.maxReportVarSize + 139 * p.maxPackageItems

theorem length_seq_le {α : Type} (e : α → List UInt8) (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, (e x).length ≤ f x) : (JAM.Codec.seq e xs).length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp [Spec.Codec.seq_nil]
  | cons x xs ih =>
    rw [Spec.Codec.seq_cons, List.length_append, List.map_cons, List.sum_cons]
    have := h x (by simp); have := ih (fun y hy => h y (by simp [hy])); omega

theorem ablob32_length (h : Std.Array U8 32#usize) : (ablob h).toList.length = 32 := by
  have := blob_ablob_length h; rwa [Spec.Codec.blob_eq] at this

theorem workResult_length (x : jam_codec.WorkResult) :
    (workResult x).encode.length ≤ 18 + JAM.resultSize (workResult x) := by
  rcases x with o | e
  · simp only [workResult, Spec.Codec.workResult_ok, Spec.Codec.var_eq, List.length_append,
      JAM.resultSize, vblob_size, vblob_toList, bytes_def, List.length_map]
    have := Spec.Codec.length_nat_le 0; have := Spec.Codec.length_nat_le o.val.length; omega
  · simp only [workResult, Spec.Codec.workResult_err, Spec.Reports.resultSize_err]
    exact le_trans (Spec.Codec.length_nat_le _) (by omega)

theorem workDigest_length (d : jam_codec.WorkDigest) :
    (workDigest d).encode.length ≤ 139 + rsize d := by
  simp only [Spec.Codec.workDigest_eq, List.length_append, Spec.Codec.length_fixed, workDigest,
    Spec.Codec.blob_eq, ablob32_length]
  have := workResult_length d.result
  have := Spec.Codec.length_nat_le d.gas_used.val
  have := Spec.Codec.length_nat_le d.import_count.val
  have := Spec.Codec.length_nat_le d.extrinsic_count.val
  have := Spec.Codec.length_nat_le d.extrinsic_size.val
  have := Spec.Codec.length_nat_le d.export_count.val
  unfold rsize; omega

theorem sum_const {α : Type} (l : List α) (c : Nat) : (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at ih ⊢; omega

theorem sum_const_comp {α β : Type} (l : List α) (f : α → β) (c : Nat) :
    (l.map ((fun _ => c) ∘ f)).sum = c * l.length := by
  have : (fun _ => c) ∘ f = fun _ => c := rfl
  rw [this, sum_const]

theorem sum_139 (l : List jam_codec.WorkDigest) :
    (l.map (fun d => 139 + rsize d)).sum = 139 * l.length + (l.map rsize).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

/-- **A report that passes `checkReportShape` has a bounded encoding**: at most
    `reportBound params` octets. -/
theorem encode_length_of_shape (params : jam_work.Params) (r : jam_codec.WorkReport) (hs : ReportSorted r)
    (h : JAM.checkReportShape (paramsOf params) (workReport r) = .ok ()) :
    (workReport r).encode.length ≤ reportBound (paramsOf params) := by
  rw [Spec.Reports.checkReportShape_eq] at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  simp only [not_and, not_le, not_not] at h1 h2 h3
  have e2 : (workReport r).segmentRootLookup.size = r.segment_root_lookup.val.length :=
    hashDict_size _ hs.2
  have e3 : (workReport r).context.prerequisites.size = r.context.prerequisites.val.length :=
    hashSet_size _ hs.1
  have e5 : ((workReport r).digests.map (JAM.resultSize ·.result)).sum = dsum rsize r.digests.val 0 := by
    simp [workReport, dsum, workDigest, Function.comp_def]; rfl
  rw [e2, e3] at h2
  rw [e5] at h3
  have hd : (workReport r).digests.length = r.digests.val.length := by simp [workReport]
  rw [hd] at h1
  have hpre : (workReport r).context.prerequisites.toList = r.context.prerequisites.val.map hashList := by
    simp only [workReport, refineContext, hashSet]; exact Spec.toList_ofList_of_sorted _ hs.1
  have hseg : (workReport r).segmentRootLookup.toList = r.segment_root_lookup.val.map hashPair := by
    simp only [workReport, hashDict]; exact Spec.toList_ofList_of_sorted_keys _ hs.2
  rw [Spec.Codec.workReport_eq, Spec.Codec.availabilitySpec_eq, Spec.Codec.refineContext_eq,
    Spec.Codec.varHashSet_eq, Spec.Codec.varHashDict_eq, Spec.Codec.varSeq_eq, Spec.Codec.varSeq_eq,
    Spec.Codec.varSeq_eq, Spec.Codec.var_eq, hpre, hseg]
  simp only [List.length_append, Spec.Codec.length_fixed, Spec.Codec.blob_eq, List.length_map]
  have hs1 : (JAM.Codec.seq id (r.context.prerequisites.val.map hashList)).length ≤
      ((r.context.prerequisites.val.map hashList).map (fun _ => 32)).sum :=
    length_seq_le _ _ _ (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp [hashList, ablob32_length])
  have hs2 : (JAM.Codec.seq (fun p => p.1 ++ p.2) (r.segment_root_lookup.val.map hashPair)).length ≤
      ((r.segment_root_lookup.val.map hashPair).map (fun _ => 64)).sum :=
    length_seq_le _ _ _ (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp [hashPair, hashList, ablob32_length])
  have hs3 : (JAM.Codec.seq JAM.WorkDigest.encode (workReport r).digests).length ≤
      ((workReport r).digests.map (fun d => 139 + JAM.resultSize d.result)).sum := by
    apply length_seq_le
    intro x hx
    simp only [workReport, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact workDigest_length y
  have hsum : ((workReport r).digests.map (fun d => 139 + JAM.resultSize d.result)).sum =
      139 * r.digests.val.length + dsum rsize r.digests.val 0 := by
    have e : ((workReport r).digests.map (fun d => 139 + JAM.resultSize d.result)) =
        r.digests.val.map (fun d => 139 + rsize d) := by
      simp [workReport, Function.comp_def, rsize, workDigest]
    rw [e, sum_139]; simp [dsum]
  have hs1' : (JAM.Codec.seq id (r.context.prerequisites.val.map hashList)).length ≤
      32 * r.context.prerequisites.val.length := by
    first
    | (rw [sum_const_comp] at hs1; exact hs1)
    | (rw [List.map_map, sum_const_comp] at hs1; exact hs1)
    | (rw [sum_const, List.length_map] at hs1; exact hs1)
  have hs2' : (JAM.Codec.seq (fun p => p.1 ++ p.2) (r.segment_root_lookup.val.map hashPair)).length ≤
      64 * r.segment_root_lookup.val.length := by
    first
    | (rw [sum_const, List.length_map] at hs2; exact hs2)
    | (rw [sum_const_comp] at hs2; exact hs2)
    | (rw [List.map_map, sum_const_comp] at hs2; exact hs2)
  rw [hsum] at hs3
  simp only [workReport, List.length_map] at hs3 h1
  simp only [workReport, vblob_size] at h3
  have hp1 : (paramsOf params).maxPackageItems = params.max_package_items.val := rfl
  have hp2 : (paramsOf params).maxReportDeps = params.max_report_deps.val := rfl
  have hp3 : (paramsOf params).maxReportVarSize = params.max_report_var_size.val := rfl
  rw [hp1] at h1; rw [hp2] at h2; rw [hp3] at h3
  have n1 := Spec.Codec.length_nat_le r.context.prerequisites.val.length
  have n2 := Spec.Codec.length_nat_le r.core.val
  have n3 := Spec.Codec.length_nat_le r.auth_gas_used.val
  have n4 := Spec.Codec.length_nat_le r.auth_trace.val.length
  have n5 := Spec.Codec.length_nat_le r.segment_root_lookup.val.length
  have n6 := Spec.Codec.length_nat_le r.digests.val.length
  simp only [workReport, refineContext, availabilitySpec, ablob32_length, reportBound, paramsOf,
    List.length_map, vblob_size, vblob_toList, bytes_def]
  have h1' : r.digests.val.length ≤ params.max_package_items.val := by
    by_contra hc; exact h1 (fun _ => by omega)
  omega

/-- Every entry of the Rust ρ′ is an entry of ρ or one of the guarantees, at the slot. -/
theorem post_rho_loop_mem (slot : U32) (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (xs : alloc.vec.Vec jam_codec.Guarantee) (j : Usize) (hj : j.val ≤ xs.length) :
    post_rho_loop slot rho xs j ⦃ r => ∀ e ∈ r.val, e ∈ rho.val ∨
      ∃ x ∈ xs.val.drop j.val, e = some { guarantee := x, time := slot } ⦄ := by
  unfold post_rho_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    have hdrop : (xs.val.drop j.val) = x :: xs.val.drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons (l := xs.val) (i := j.val) (by scalar_tac), hx]
    split
    · rename_i hlt2
      step with alloc.vec.Vec.index_mut_usize_spec xs j (by scalar_tac) as ⟨pp, hg1, hback⟩
      rcases pp with ⟨g1, back⟩
      simp only at hg1 hback
      step as ⟨g2⟩
      step with alloc.vec.Vec.index_mut_usize_spec rho c (by scalar_tac) as ⟨pq, ho, hback1⟩
      rcases pq with ⟨o, back1⟩
      simp only at ho hback1
      step as ⟨j1, hj1⟩
      rw [hback, hback1]
      step with post_rho_loop_mem slot (rho.set c (some { guarantee := g1, time := slot })) (xs.set j g2) j1
        (by simp; scalar_tac) as ⟨r, hr⟩
      rename_i e he
      rcases hr e he with h1 | ⟨y, hy, rfl⟩
      · simp only [alloc.vec.Vec.set_val_eq] at h1
        rcases List.mem_or_eq_of_mem_set h1 with h2 | h2
        · exact Or.inl h2
        · right; exact ⟨x, by rw [hdrop]; simp, by rw [h2, hg1, ← hx]⟩
      · right
        simp only [alloc.vec.Vec.set_val_eq, hj1] at hy
        rw [List.drop_set_of_lt (by omega)] at hy
        exact ⟨y, by rw [hdrop]; exact List.mem_cons_of_mem _ hy, rfl⟩
    · rename_i hge
      step as ⟨j1, hj1⟩
      step with post_rho_loop_mem slot rho xs j1 (by scalar_tac) as ⟨r, hr⟩
      rename_i e he
      rcases hr e he with h1 | ⟨y, hy, rfl⟩
      · exact Or.inl h1
      · right; rw [hj1] at hy; exact ⟨y, by rw [hdrop]; exact List.mem_cons_of_mem _ hy, rfl⟩
  · simp only [WP.spec_ok]
    intro e he; exact Or.inl he
termination_by xs.length - j.val
decreasing_by all_goals (simp_wf; scalar_tac)

/-- Every entry of the Rust transition's ρ′ is an entry of ρ or one of the guarantees. -/
theorem guarantees_mem {H E A : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (ainst : LookupAnchor A) (a : A) (g : JAM.RefineContext → Bool) (hA : AnchorRefines (ainst.known a) g)
    (params : jam_work.Params) (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : alloc.vec.Vec jam_codec.Guarantee)
    (hall : ∀ x ∈ xs.val, GuaranteeOk x) :
    guarantees hinst einst ainst params a i delta rho xs ⦃ r => ∀ o, r = .Ok o →
      ∀ e ∈ o.assignments.val, e ∈ rho.val ∨ ∃ x ∈ xs.val, e = some { guarantee := x, time := i.slot } ⦄ := by
  unfold guarantees
  step with cores_ordered_spec (alloc.vec.Vec.deref xs) as ⟨b, hb⟩
  simp only [deref_val] at hb
  by_cases hb1 : b = true
  · simp only [hb1, ↓reduceIte]
    have hpw0 := Spec.Reports.orderedUniqByNat_pairwise _ _ (hb ▸ hb1)
    have hpw : (xs.val.map (fun x => x.report.core.val)).Pairwise (· < ·) := by
      simpa [List.map_map, Function.comp_def, guarantee, workReport] using hpw0
    have hxs : xs.val.length ≤ 2 ^ 16 := by
      have := length_le_of_pairwise_lt _ hpw 0 (2 ^ 16) (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        refine ⟨Nat.zero_le _, ?_⟩
        have := y.report.core.hmax; simp at this ⊢; omega)
      simpa using this
    unfold first_pass
    step with assignments_spec hinst hH params i g hi.1 as ⟨cur, hcur⟩
    step with prior_assignments_spec hinst hH params i g hi.1 as ⟨prior, hprior⟩
    step with sortedSet_empty_spec _ octets32 as ⟨rep0, hrep0, hinv0⟩
    step with first_pass_loop_spec hinst hH einst c hE params i g delta hd (alloc.vec.Vec.deref rho)
      (alloc.vec.Vec.deref xs) (by simpa using hxs) (by simpa using hall) cur prior hcur hprior rep0 hinv0
      0#usize (by simp) (by rw [hrep0]; simp) as ⟨r, _⟩
    rcases r with r1 | e
    · step with reported_packages_spec (alloc.vec.Vec.deref xs) (by simpa using hxs) as ⟨p, hp, hpinv, _⟩
      step with sortedMap_len_spec _ octets32 octets32 p hpinv as ⟨n, _⟩
      split
      · simp
      · unfold second_pass
        step with second_pass_loop_spec ainst a g hA params i hi delta hd p hpinv (alloc.vec.Vec.deref xs)
          (by simpa using hall) 0#usize (by simp) as ⟨r2, _⟩
        rcases r2 with u | e2
        · unfold post_rho
          step with post_rho_loop_mem i.slot rho xs 0#usize (by simp) as ⟨ρ', hρ'⟩
          intro o ho
          simp only [core.result.Result.Ok.injEq] at ho
          subst ho
          intro e he
          have h0 : (0#usize : Usize).val = 0 := rfl
          simpa [h0] using hρ' e he
        · simp
    · simp
  · simp only [Bool.not_eq_true] at hb1
    simp [hb1]

/-- **ρ′ satisfies `RhoInv`** (closing `hfit` for the assurances theorem at the next block): if ρ
    does, every guarantee's report carries its order invariants, and `reportBound params` fits in a
    `usize`, then the ρ′ of a successful transition does. The placed reports' `hfit` comes from their
    shape check through `encode_length_of_shape`, not from `GuaranteeOk`. -/
theorem guarantees_rhoInv {H E A : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (ainst : LookupAnchor A) (a : A) (g : JAM.RefineContext → Bool) (hA : AnchorRefines (ainst.known a) g)
    (params : jam_work.Params) (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : alloc.vec.Vec jam_codec.Guarantee)
    (hall : ∀ x ∈ xs.val, GuaranteeOk x) (hρ : RhoInv rho.val)
    (hK : reportBound (paramsOf params) ≤ Usize.max) :
    guarantees hinst einst ainst params a i delta rho xs ⦃ r => ∀ o, r = .Ok o → RhoInv o.assignments.val ⦄ := by
  have h1 := guarantees_spec hinst hH einst c hE ainst a g hA params i hi delta hd rho xs hall
  have h2 := guarantees_mem hinst hH einst c hE ainst a g hA params i hi delta hd rho xs hall
  apply WP.spec_mono (WP.spec_and h1 h2)
  rintro r ⟨hr1, hr2⟩ o rfl
  have hshape := Spec.Reports.guarantees_ok_shape _ _ _ _ _ _ _ (by rw [← hr1]; rfl)
  intro e he a hea
  rcases hr2 o rfl e he with hm | ⟨x, hx, rfl⟩
  · exact hρ e hm a hea
  · simp only [Option.some.injEq] at hea
    subst hea
    refine ⟨(hall x hx).1, le_trans (encode_length_of_shape params x.report (hall x hx).1 ?_) hK⟩
    exact hshape (guarantee x) (List.mem_map_of_mem hx)

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- `reportBound` fits in a `usize` for the full chain parameters, on 32- and 64-bit. -/
theorem reportBound_full : reportBound JAM.Params.full ≤ Usize.max :=
  le_trans (by decide) usize_max_ge

/-- `reportBound` fits in a `usize` for the tiny chain parameters, on 32- and 64-bit. -/
theorem reportBound_tiny : reportBound JAM.Params.tiny ≤ Usize.max :=
  le_trans (by decide) usize_max_ge

end Refines.JamReports
