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

end Refines.JamReports
