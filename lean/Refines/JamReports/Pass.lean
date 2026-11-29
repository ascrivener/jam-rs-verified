import Refines.JamReports.Guarantee
import Refines.JamAccount
import Refines.JamAssurances.Basic

/-! # Reports (`crates/jam-reports`): the per-report checks of the two passes -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Bridge.Account Bridge.JamCollections Refines.JamCodec Refines.JamCollections

theorem accounts_get (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : AccountsInv delta) (s : U32) :
    jam_collections.SortedMap.get jam_collections.U32.Insts.Jam_collectionsKey delta s ⦃ r =>
      r.map accountOf = (accountsOf delta).get? s.val ⦄ := by
  have := sortedMap_get_spec _ u32Nat accountOf u32_keyRefines delta s hd.1
  apply WP.spec_mono this
  intro r hr
  rw [hr, accountsOf, Std.ExtTreeMap.get?_eq_getElem?]; rfl

@[step] theorem check_service_spec (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : AccountsInv delta) (d : jam_codec.WorkDigest) :
    check_service delta d ⦃ r => unitResult r = Spec.Reports.checkServices (accountsOf delta) [workDigest d] ⦄ := by
  unfold check_service
  step with accounts_get delta hd d.service as ⟨o, ho⟩
  simp only [Spec.Reports.checkServices, workDigest]
  rw [← ho]
  rcases o with _ | a
  · simp [unitResult, reportsError]
  · simp only [Option.map_some]
    split
    · rename_i h
      have : ¬ d.gas_limit.val ≥ (accountOf a).minAccGas := by
        simp only [accountOf]; simp only [UScalar.lt_equiv] at h; omega
      simp [this, unitResult, reportsError]
    · rename_i h
      have : d.gas_limit.val ≥ (accountOf a).minAccGas := by
        simp only [accountOf]; simp only [UScalar.lt_equiv] at h; omega
      simp [this, unitResult]

theorem checkServices_cons (δ : JAM.Accounts) (d : JAM.WorkDigest) (ds : List JAM.WorkDigest) :
    Spec.Reports.checkServices δ (d :: ds) =
      match Spec.Reports.checkServices δ [d] with
      | .error e => .error e
      | .ok () => Spec.Reports.checkServices δ ds := by
  simp only [Spec.Reports.checkServices]
  cases δ.get? d.service with
  | none => rfl
  | some a => by_cases h : d.gasLimit ≥ a.minAccGas <;> simp [h]

theorem check_services_loop_spec (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : AccountsInv delta) (ds : Slice jam_codec.WorkDigest) (j : Usize) (hj : j.val ≤ ds.length) :
    check_services_loop delta ds j ⦃ r =>
      unitResult r = Spec.Reports.checkServices (accountsOf delta) ((ds.val.drop j.val).map workDigest) ⦄ := by
  unfold check_services_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨wd, hwd⟩
    step with check_service_spec delta hd wd as ⟨r, hr⟩
    rw [List.drop_eq_getElem_cons (l := ds.val) (i := j.val) (by scalar_tac), List.map_cons, ← hwd,
      checkServices_cons, ← hr]
    rcases r with u | e
    · simp only [unitResult]
      step as ⟨j1, hj1⟩
      step with check_services_loop_spec delta hd ds j1 (by scalar_tac) as ⟨r2, hr2⟩
      rw [← hj1, ← hr2]; rfl
    · simp [unitResult]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by ds.length - j.val
decreasing_by scalar_decr_tac

@[step] theorem check_services_spec (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : AccountsInv delta) (ds : Slice jam_codec.WorkDigest) :
    check_services delta ds ⦃ r =>
      unitResult r = Spec.Reports.checkServices (accountsOf delta) (ds.val.map workDigest) ⦄ := by
  unfold check_services
  apply WP.spec_mono (check_services_loop_spec delta hd ds 0#usize (by simp))
  intro r hr; simpa using hr

theorem pool_contains_loop_spec (pool : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize)
    (j : Usize) (hj : j.val ≤ pool.length) :
    pool_contains_loop pool h j ⦃ b => b = ((pool.val.drop j.val).map octets32).contains (octets32 h) ⦄ := by
  unfold pool_contains_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := pool.val) (i := j.val) (by scalar_tac), List.map_cons,
      List.contains_cons, ← ha]
    simp only [octets32_eq] at *
    split
    · rename_i hb1; rw [hb1] at hb
      have e : hashList a = hashList h := by simpa using hb.symm
      simp [e]
    · rename_i hb1
      simp only [Bool.not_eq_true] at hb1
      rw [hb1] at hb
      step as ⟨j1, hj1⟩
      step with pool_contains_loop_spec pool h j1 (by scalar_tac) as ⟨b2, hb2⟩
      rw [hb2, hj1, ← octets32_eq, ← octets32_eq]
      simp only [octets32_eq]
      have e : hashList a ≠ hashList h := by simpa using hb.symm
      have e' : hashList h ≠ hashList a := fun x => e x.symm
      simp [e']
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by pool.length - j.val
decreasing_by scalar_decr_tac

/-- The authorizer pool of core `c` contains `h` (jam-lean `(i.authPools.getD c []).contains h`). -/
@[step] theorem authorized_spec (pools : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (c : Usize)
    (h : Std.Array U8 32#usize) :
    authorized pools c h ⦃ b =>
      b = ((pools.val.map fun p => p.val.map octets32).getD c.val []).contains (octets32 h) ⦄ := by
  unfold authorized
  dsimp only
  split
  · rename_i hlt
    step as ⟨v, hv⟩
    unfold pool_contains
    apply WP.spec_mono (pool_contains_loop_spec _ h 0#usize (by simp))
    intro b hb
    rw [hb, List.getD_eq_getElem _ _ (by simp; scalar_tac)]
    simp [hv]
  · simp only [WP.spec_ok]
    rw [List.getD_eq_default _ _ (by simp; scalar_tac)]; rfl

/-- $\rho[c]$ is empty (jam-lean `(ρ.getD c none).isNone`). -/
@[step] theorem core_free_spec (rho : Slice (Option jam_codec.AvailAssignment)) (c : Usize) :
    core_free rho c ⦃ b => b = ((availAssignments rho.val).getD c.val none).isNone ⦄ := by
  unfold core_free
  rw [Refines.JamAssurances.getD_availAssignments_isNone]
  dsimp only
  split
  · step as ⟨o, ho⟩
    rw [List.getD_eq_getElem _ _ (by scalar_tac), ← ho]
  · simp only [WP.spec_ok]
    rw [List.getD_eq_default _ _ (by scalar_tac)]; rfl

theorem setInv_length (s : jam_collections.SortedSet (Std.Array U8 32#usize)) (h : SetInv octets32 s) :
    s.val.length = (sortedSet octets32 s).size := by
  unfold sortedSet
  rw [Std.ExtTreeSet.size_ofList, List.length_map]
  exact (show List.Pairwise _ _ from h).imp (fun hab => by simp [hab])

theorem insert_keys_loop_spec (reporters : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hinv : SetInv octets32 reporters) (ks : alloc.vec.Vec (Std.Array U8 32#usize)) (k : Usize)
    (hk : k.val ≤ ks.length)
    (hcap : (sortedSet octets32 reporters).size + (ks.length - k.val) < Usize.max) :
    first_pass_loop0_loop0 reporters ks k ⦃ r =>
      sortedSet octets32 r = ((ks.val.drop k.val).map octets32).foldl (·.insert ·)
        (sortedSet octets32 reporters) ∧ SetInv octets32 r ∧
      (sortedSet octets32 r).size ≤ (sortedSet octets32 reporters).size + (ks.length - k.val) ⦄ := by
  unfold first_pass_loop0_loop0
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step with sortedSet_insert_spec _ octets32 octets32_keyRefines reporters a hinv
      (by rw [setInv_length _ hinv]; scalar_tac) as ⟨r1, hr1, hinv1⟩
    have hs1 : (sortedSet octets32 r1).size ≤ (sortedSet octets32 reporters).size + 1 := by
      rw [hr1]; exact Std.ExtTreeSet.size_insert_le
    step as ⟨k1, hk1⟩
    step with insert_keys_loop_spec r1 hinv1 ks k1 (by scalar_tac) (by scalar_tac) as ⟨r, hr, hinvr, hsz⟩
    refine ⟨?_, hinvr, by scalar_tac⟩
    rw [hr, hk1, hr1, List.drop_eq_getElem_cons (l := ks.val) (i := k.val) (by scalar_tac), List.map_cons,
      List.foldl_cons, ha]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp [hinv]
termination_by ks.length - k.val
decreasing_by scalar_decr_tac

/-- A Rust reporters result as jam-lean's. -/
def setRes : core.result.Result (jam_collections.SortedSet (Std.Array U8 32#usize)) ReportsError →
    Except JAM.ReportsError JAM.OctetSet
  | .Ok s => .ok (sortedSet octets32 s)
  | .Err e => .error (reportsError e)

/-- What the first pass assumes of each guarantee: its report's order invariants (established by
    the decoder) and an encoding that fits in a `usize` (`hfitX`). -/
def GuaranteeOk (g : jam_codec.Guarantee) : Prop :=
  ReportSorted g.report ∧ (workReport g.report).encode.length ≤ Usize.max

theorem shape_ok_len (params : jam_work.Params) (r : jam_codec.WorkReport)
    (h : JAM.checkReportShape (paramsOf params) (workReport r) = .ok ()) :
    r.digests.val.length ≤ params.max_package_items.val := by
  rw [Spec.Reports.checkReportShape_eq] at h
  split at h
  · cases h
  · rename_i h1; simp only [not_not] at h1
    have : (workReport r).digests.length = r.digests.val.length := by simp [workReport]
    have hp : (paramsOf params).maxPackageItems = params.max_package_items.val := rfl
    omega

theorem first_pass_loop_spec {H E : Type} (hinst : jam_hash.Blake2b256 H)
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
        (availAssignments rho.val) (sortedSet octets32 reporters) ((xs.val.drop j.val).map guarantee) ⦄ := by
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
      have h0 : (0#usize : Usize).val = 0 := rfl
      simp only [h0, List.drop_zero] at hr1 hsz1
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
                step with first_pass_loop_spec hinst hH einst c hE params i g delta hd rho xs hxs hall
                  cur prior hcur hprior r1 hinv1 j1 (by scalar_tac)
                  (by simp only [vec_length] at hsz1; scalar_tac) as ⟨res, hres⟩
                rw [hres, hj1, hr1]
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
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; rfl
termination_by xs.length - j.val
decreasing_by scalar_decr_tac

end Refines.JamReports
