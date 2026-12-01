import Refines.JamReports.Size

/-! # Reports: the reporters set the guarantees transition returns is ascending

`first_pass_loop_spec'` is jam-reports' `first_pass_loop_spec` with `SetInv` of the reporters result
added (the same proof); `guarantees_reporters` lifts it to `guarantees`. Block import's
`after_guarantees_spec` takes `SetInv` of the guarantees stage's reporters. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Reporters

open jam_reports Bridge Bridge.Work Bridge.Account Bridge.JamCollections Refines.JamCodec Refines.JamCollections
  Refines.JamReports

theorem first_pass_loop_spec' {H E : Type} (hinst : jam_hash.Blake2b256 H)
    (hH : HashRefines hinst.hash256) (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (params : jam_work.Params) (i : ReportsInput)
    (g : JAM.RefineContext → Bool)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : Slice (Option jam_codec.AvailAssignment)) (xs : Slice jam_codec.Guarantee)
    (hxs : xs.length ≤ 2 ^ 16) (hall : ∀ x ∈ xs.val, GuaranteeOk x) (cur prior : assign.Assignments)
    (hcur : AssignAgrees cur (JAM.assignments (paramsOf params) (reportsInput i g)))
    (hprior : AssignAgrees prior (JAM.priorAssignments (paramsOf params) (reportsInput i g)))
    (reporters : jam_collections.SortedSet (Std.Array U8 32#usize)) (hinv : SetInv octets32 reporters)
    (j : Usize) (hj : j.val ≤ xs.length) (hsize : (sortedSet octets32 reporters).size ≤ 3 * j.val) :
    first_pass_loop0 hinst einst params i delta rho xs cur prior reporters j ⦃ res =>
      setRes res = Spec.Reports.firstPass (paramsOf params) c (reportsInput i g) (accountsOf delta)
        (availAssignments rho.val) (sortedSet octets32 reporters) ((xs.val.drop j.val).map guarantee) ∧
      ∀ s, res = .Ok s → SetInv octets32 s ⦄ := by
  unfold first_pass_loop0
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    have hxok : GuaranteeOk x := hall x (by rw [hx]; exact List.getElem_mem _)
    rw [List.drop_eq_getElem_cons (l := xs.val) (i := j.val) (by scalar_tac), List.map_cons, ← hx,
      Spec.Reports.firstPass, Spec.Reports.guaranteeStep_eq]
    step with check_guarantee_spec hinst hH einst c hE params i g cur prior hcur hprior x hxok.1 hxok.2
      as ⟨r, hr⟩
    rw [← hr]
    rcases r with ks | e
    · simp only [keysRes]
      have hks3 : ks.val.length ≤ 3 := by
        have := Spec.Reports.checkGuarantee_ok_length _ _ _ _ _ hr.symm
        simpa using this
      step with insert_keys_loop_spec reporters hinv ks 0#usize (by simp)
        (by simp only [vec_length]; have := usize_max_le
            have : Usize.max ≥ 2 ^ 32 - 1 := by
              rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
            omega) as ⟨r1, hr1, hinv1, hsz1⟩
      simp only [List.drop_zero] at hr1 hsz1
      step with check_report_shape_spec params x.report hxok.1 as ⟨s1, hs1⟩
      have hg : (guarantee x).report = workReport x.report := rfl
      rw [hg, ← hs1]
      rcases s1 with u | e
      · simp only [unitResult]
        have hn := shape_ok_len params x.report (by rw [← hs1]; rfl)
        have hact : (reportsInput i g).activeEd.length = i.active_ed.val.length := by simp [reportsInput]
        have hcore : (workReport x.report).core = x.report.core.val := rfl
        step as ⟨i2, hi2⟩
        have hi2v : i2.val = x.report.spec.erasure_shards.val := by rw [hi2, cast_usize_u16]
        have hes : (workReport x.report).spec.erasureShards = x.report.spec.erasure_shards.val := rfl
        split
        · rename_i hne
          have : ¬ (workReport x.report).spec.erasureShards = (reportsInput i g).activeEd.length := by
            simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, alloc.vec.Vec.len_val] at hne
            rw [hes, hact, ← hi2v]; exact hne
          simp only [this, not_false_eq_true, ↓reduceIte]; simp [setRes, reportsError]
        rename_i heq
        have : (workReport x.report).spec.erasureShards = (reportsInput i g).activeEd.length := by
          simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, alloc.vec.Vec.len_val, not_not] at heq
          rw [hes, hact, ← hi2v]; exact heq
        simp only [this, not_true_eq_false, ↓reduceIte]
        step as ⟨i4, hi4⟩
        have hi4v : i4.val = x.report.core.val := by rw [hi4, cast_usize_u16]
        step as ⟨b, hb⟩
        rw [hi4v, ← hcore] at hb
        split
        · rename_i hb1
          rw [hb1] at hb
          simp only [← hb, not_true_eq_false, ↓reduceIte]
          step as ⟨i5, hi5⟩
          have hi5v : i5.val = x.report.core.val := by rw [hi5, cast_usize_u16]
          step as ⟨b1, hb1'⟩
          have hpool : (reportsInput i g).authPools = (alloc.vec.Vec.deref i.auth_pools).val.map
              (fun p => p.val.map octets32) := by simp [reportsInput]
          have hauth : (workReport x.report).authorizerHash.toList = octets32 x.report.authorizer_hash := by
            simp [workReport, octets32]
          rw [hi5v, ← hcore, ← hpool, ← hauth] at hb1'
          split
          · rename_i hb2
            rw [hb2] at hb1'
            simp only [← hb1', not_true_eq_false, ↓reduceIte]
            step as ⟨r2, hr2⟩
            have hdig : (workReport x.report).digests = (alloc.vec.Vec.deref x.report.digests).val.map
                workDigest := by simp [workReport]
            rw [← hdig] at hr2
            rw [← hr2]
            rcases r2 with u2 | e2
            · simp only [unitResult]
              have hlen : (alloc.vec.Vec.deref x.report.digests).length < 2 ^ 32 := by
                have := u32_lt params.max_package_items; simp only [slice_length, deref_val]; omega
              step as ⟨s3, h1, h2, h3, h4, h5, h6⟩
              step as ⟨i6, hi6⟩
              have hgas : ((workReport x.report).digests.map (·.gasLimit)).sum = s3.gas_limit.val := by
                rw [digests_sum, h6]; simp [workDigest]
              have hrag : (paramsOf params).reportAccGas = params.report_acc_gas.val := rfl
              split
              · rename_i hgt
                have : ¬ ((workReport x.report).digests.map (·.gasLimit)).sum ≤
                    (paramsOf params).reportAccGas := by
                  simp only [gt_iff_lt, UScalar.lt_equiv, hi6, cast_u128_u64] at hgt
                  rw [hgas, hrag]; omega
                simp only [this, not_false_eq_true, ↓reduceIte]; simp [setRes, reportsError]
              rename_i hle
              have : ((workReport x.report).digests.map (·.gasLimit)).sum ≤
                  (paramsOf params).reportAccGas := by
                simp only [gt_iff_lt, UScalar.lt_equiv, hi6, cast_u128_u64, not_lt] at hle
                rw [hgas, hrag]; omega
              simp only [this, not_true_eq_false, ↓reduceIte]
              step with check_report_load_spec params x.report hn as ⟨r3, hr3⟩
              rw [← hr3]
              rcases r3 with u3 | e3
              · simp only [unitResult]
                step as ⟨j1, hj1⟩
                step with first_pass_loop_spec' hinst hH einst c hE params i g delta hd rho xs hxs hall
                  cur prior hcur hprior r1 hinv1 j1 (by scalar_tac)
                  (by simp only [vec_length] at hsz1; scalar_tac) as ⟨res, hres, hresi⟩
                exact ⟨by rw [hres, hj1, hr1], hresi⟩
              · simp [unitResult, setRes]
            · simp [unitResult, setRes]
          · rename_i hb2
            simp only [Bool.not_eq_true] at hb2
            rw [hb2] at hb1'
            simp only [← hb1', Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
            simp [setRes, reportsError]
        · rename_i hb1
          simp only [Bool.not_eq_true] at hb1
          rw [hb1] at hb
          simp only [← hb, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          simp [setRes, reportsError]
      · simp [unitResult, setRes]
    · simp [keysRes, setRes]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    refine ⟨rfl, ?_⟩
    intro s hs
    cases hs
    exact hinv
termination_by xs.length - j.val
decreasing_by scalar_decr_tac

/-- **The guarantees transition's reporters set is ascending** on success. -/
theorem guarantees_reporters {H E A : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (ainst : LookupAnchor A) (a : A) (g : JAM.RefineContext → Bool) (hA : AnchorRefines (ainst.known a) g)
    (params : jam_work.Params) (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : alloc.vec.Vec jam_codec.Guarantee)
    (hall : ∀ x ∈ xs.val, GuaranteeOk x) :
    guarantees hinst einst ainst params a i delta rho xs ⦃ r => ∀ o, r = .Ok o → SetInv octets32 o.reporters ⦄ := by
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
    step with first_pass_loop_spec' hinst hH einst c hE params i g delta hd (alloc.vec.Vec.deref rho)
      (alloc.vec.Vec.deref xs) (by simpa using hxs) (by simpa using hall) cur prior hcur hprior rep0 hinv0
      0#usize (by simp) (by rw [hrep0]; simp) as ⟨r, _hr0, hri⟩
    rcases r with r1 | e
    · have hr1 := hri r1 rfl
      step with reported_packages_spec (alloc.vec.Vec.deref xs) (by simpa using hxs) as ⟨p, hp, hpinv, hplen⟩
      step with sortedMap_len_spec _ octets32 octets32 p hpinv as ⟨n, hn⟩
      split
      · simp
      unfold second_pass
      step with second_pass_loop_spec ainst a g hA params i hi delta hd p hpinv (alloc.vec.Vec.deref xs)
        (by simpa using hall) 0#usize (by simp) as ⟨r2, hr2⟩
      rcases r2 with u | e2
      · unfold post_rho
        have h0 : (0#usize : Usize).val = 0 := rfl
        step with post_rho_loop_spec i.slot rho xs 0#usize (by simp) (by
          simp only [h0, List.drop_zero]
          exact hpw.imp (fun h => Nat.ne_of_lt h)) as ⟨ρ', hρ'⟩
        intro o ho
        cases ho
        exact hr1
      · simp
    · simp
  · simp only [Bool.not_eq_true] at hb1
    simp [hb1]

end Refines.JamBlock.Reporters
