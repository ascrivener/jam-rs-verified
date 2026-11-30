import Refines.JamReports.Pass2
import Refines.JamEd25519.Verify
import Refines.JamHash.Blake2b

/-! # Reports (`crates/jam-reports`): the guarantees transition (jam-lean `JAM.guarantees`) -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Bridge.Account Bridge.JamCollections Refines.JamCodec
  Refines.JamCollections

/-- The pair $(r_s)_p \mapsto (r_s)_e$ of a Rust guarantee's report, bridged. -/
def pkgPair (g : jam_codec.Guarantee) : List UInt8 × List UInt8 :=
  ((workReport g.report).spec.packageHash.toList, (workReport g.report).spec.segmentRoot.toList)

theorem mapInv_length (m : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (h : MapInv octets32 m) : m.val.length = (hmap m).size := by
  unfold hmap sortedMap
  rw [Std.ExtTreeMap.size_ofList, List.length_map]
  have : (m.val.map (entry octets32 octets32)).map Prod.fst = m.val.map (fun e => octets32 e.key) :=
    map_entry_fst _ _ _
  have h' := (show List.Pairwise _ _ from h)
  rw [← this, List.pairwise_map] at h'
  exact h'.imp (fun hab => by simp [hab])

theorem reported_packages_loop_spec (xs : Slice jam_codec.Guarantee) (hxs : xs.length ≤ 2 ^ 16)
    (p : jam_collections.SortedMap (Std.Array U8 32#usize) (Std.Array U8 32#usize))
    (hp : MapInv octets32 p) (j : Usize) (hj : j.val ≤ xs.length) (hsz : (hmap p).size ≤ j.val) :
    reported_packages_loop xs p j ⦃ r =>
      hmap r = (hmap p).insertMany ((xs.val.drop j.val).map pkgPair) ∧ MapInv octets32 r ∧
      (hmap r).size ≤ xs.length ⦄ := by
  unfold reported_packages_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    have hcap : p.val.length < Usize.max := by
      rw [mapInv_length p hp]
      have : Usize.max ≥ 2 ^ 32 - 1 := by
        rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
      scalar_tac
    step with sortedMap_insert_spec _ octets32 octets32 octets32_keyRefines p x.report.spec.package_hash
      x.report.spec.segment_root hp hcap as ⟨p1, hp1, hinv1⟩
    have hs1 : (hmap p1).size ≤ (hmap p).size + 1 := by
      unfold hmap; rw [hp1]; exact Std.ExtTreeMap.size_insert_le
    step as ⟨j1, hj1⟩
    step with reported_packages_loop_spec xs hxs p1 hinv1 j1 (by scalar_tac) (by scalar_tac)
      as ⟨r, hr, hinvr, hszr⟩
    refine ⟨?_, hinvr, hszr⟩
    rw [hr, hj1, List.drop_eq_getElem_cons (l := xs.val) (i := j.val) (by scalar_tac), List.map_cons,
      Std.ExtTreeMap.insertMany_cons, ← hx]
    unfold hmap
    rw [hp1]
    simp [pkgPair, workReport, availabilitySpec, octets32]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp only [List.map_nil, Std.ExtTreeMap.insertMany_nil, true_and]
    exact ⟨hp, by scalar_tac⟩
termination_by xs.length - j.val
decreasing_by scalar_decr_tac

/-- The reported packages $\{(r_s)_p \mapsto (r_s)_e\}$ (jam-lean's `p`). -/
@[step] theorem reported_packages_spec (xs : Slice jam_codec.Guarantee) (hxs : xs.length ≤ 2 ^ 16) :
    reported_packages xs ⦃ p =>
      hmap p = Std.ExtTreeMap.ofList (xs.val.map pkgPair) ∧ MapInv octets32 p ∧
      p.val.length = (hmap p).size ⦄ := by
  unfold reported_packages
  step with sortedMap_empty_spec _ octets32 octets32 as ⟨p0, hp0, hinv0⟩
  step with reported_packages_loop_spec xs hxs p0 hinv0 0#usize (by simp)
    (by unfold hmap; rw [hp0]; simp) as ⟨r, hr, hinvr, _⟩
  refine ⟨?_, hinvr, mapInv_length r hinvr⟩
  rw [hr, Std.ExtTreeMap.ofList_eq_insertMany_empty]
  unfold hmap; rw [hp0]; simp

/-- ρ′ one guarantee at a time: with $g$'s core not among the rest, placing $g$ first and then the
    rest is jam-lean's `postRho`. -/
theorem postRho_cons (ρ : JAM.AvailAssignments) (g : JAM.Guarantee) (gs : List JAM.Guarantee)
    (s : Nat) (hd : ∀ h ∈ gs, h.report.core ≠ g.report.core) :
    Spec.Reports.postRho ρ (g :: gs) s =
      Spec.Reports.postRho (ρ.set g.report.core (some { guarantee := g, time := s })) gs s := by
  unfold Spec.Reports.postRho
  apply List.ext_getElem (by simp)
  intro c h1 h2
  simp only [List.getElem_mapIdx, List.find?_cons, List.getElem_set]
  by_cases hc : g.report.core = c
  · subst hc
    have : gs.find? (·.report.core == g.report.core) = none := by
      rw [List.find?_eq_none]; intro h hh; simpa using hd h hh
    simp [this]
  · have : (g.report.core == c) = false := by simpa using hc
    simp [this, hc]

@[step] theorem placeholder_spec : placeholder ⦃ _ => True ⦄ := by
  unfold placeholder jam_codec.HashSet.empty jam_codec.HashDict.empty
  simp

theorem post_rho_loop_spec (slot : U32) (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (xs : alloc.vec.Vec jam_codec.Guarantee) (j : Usize) (hj : j.val ≤ xs.length)
    (hd : ((xs.val.drop j.val).map (·.report.core.val)).Pairwise (· ≠ ·)) :
    post_rho_loop slot rho xs j ⦃ r =>
      availAssignments r.val = Spec.Reports.postRho (availAssignments rho.val)
        ((xs.val.drop j.val).map guarantee) slot.val ⦄ := by
  unfold post_rho_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    have hcv : c.val = x.report.core.val := by rw [hc, cast_usize_u16]
    have hdrop : (xs.val.drop j.val) = x :: xs.val.drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons (l := xs.val) (i := j.val) (by scalar_tac), hx]
    rw [hdrop] at hd
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hd
    have hdist : ∀ h ∈ (xs.val.drop (j.val + 1)).map guarantee,
        h.report.core ≠ (guarantee x).report.core := by
      intro h hh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hh
      have := hd.1 y.report.core.val ⟨y, hy, rfl⟩
      simp only [guarantee, workReport]; exact fun e => this e.symm
    rw [hdrop, List.map_cons, postRho_cons _ _ _ _ hdist]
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
      step with post_rho_loop_spec slot (rho.set c (some { guarantee := g1, time := slot })) (xs.set j g2) j1
        (by simp; scalar_tac)
        (by rw [hj1]; simp only [alloc.vec.Vec.set_val_eq]; rw [List.drop_set_of_lt (by omega)]; exact hd.2)
        as ⟨r, hr⟩
      rw [hr, hj1]
      simp only [alloc.vec.Vec.set_val_eq]
      rw [List.drop_set_of_lt (by omega), availAssignments, List.map_set, hg1, ← hx]
      congr 2
    · rename_i hge
      step as ⟨j1, hj1⟩
      step with post_rho_loop_spec slot rho xs j1 (by scalar_tac) (by rw [hj1]; exact hd.2) as ⟨r, hr⟩
      rw [hr, hj1, List.set_eq_of_length_le]
      simp only [availAssignments, List.length_map, guarantee, workReport]
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, not_lt, vec_length] at hge
      omega
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    unfold Spec.Reports.postRho
    apply List.ext_getElem (by simp)
    intro c h1 h2
    simp
termination_by xs.length - j.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem length_le_of_pairwise_lt (l : List Nat) (h : l.Pairwise (· < ·)) (M N : Nat)
    (hb : ∀ x ∈ l, M ≤ x ∧ x < N) : l.length ≤ N - M := by
  induction l generalizing M with
  | nil => simp
  | cons a rest ih =>
    simp only [List.pairwise_cons] at h
    have ha := hb a (by simp)
    have := ih h.2 (a + 1) (fun x hx => ⟨h.1 x hx, (hb x (by simp [hx])).2⟩)
    simp only [List.length_cons]; omega

/-- **The guarantees transition** (jam-lean `JAM.guarantees`, GP §11.3–11.5): the Rust `guarantees`
    returns, without panicking, jam-lean's result on the bridged inputs (the same error, in jam-lean's
    check order, or the same ρ′, reporters and reported packages). -/
theorem guarantees_spec {H E A : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (ainst : LookupAnchor A) (a : A) (g : JAM.RefineContext → Bool) (hA : AnchorRefines (ainst.known a) g)
    (params : jam_work.Params) (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : alloc.vec.Vec jam_codec.Guarantee)
    (hall : ∀ x ∈ xs.val, GuaranteeOk x) :
    guarantees hinst einst ainst params a i delta rho xs ⦃ r =>
      reportsResult r = JAM.guarantees (paramsOf params) c (reportsInput i g) (accountsOf delta)
        (availAssignments rho.val) (xs.val.map guarantee) ⦄ := by
  rw [Spec.Reports.guarantees_eq]
  unfold guarantees
  step with cores_ordered_spec (alloc.vec.Vec.deref xs) as ⟨b, hb⟩
  simp only [deref_val] at hb
  rw [← hb]
  by_cases hb1 : b = true
  · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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
    -- first pass
    unfold first_pass
    step with assignments_spec hinst hH params i g hi.1 as ⟨cur, hcur⟩
    step with prior_assignments_spec hinst hH params i g hi.1 as ⟨prior, hprior⟩
    step with sortedSet_empty_spec _ octets32 as ⟨rep0, hrep0, hinv0⟩
    step with first_pass_loop_spec hinst hH einst c hE params i g delta hd (alloc.vec.Vec.deref rho)
      (alloc.vec.Vec.deref xs) (by simpa using hxs) (by simpa using hall) cur prior hcur hprior rep0 hinv0
      0#usize (by simp) (by rw [hrep0]; simp) as ⟨r, hr⟩
    have h0 : (0#usize : Usize).val = 0 := rfl
    simp only [h0, List.drop_zero, deref_val, hrep0] at hr
    rw [← hr]
    rcases r with r1 | e
    · simp only [setRes]
      step with reported_packages_spec (alloc.vec.Vec.deref xs) (by simpa using hxs) as ⟨p, hp, hpinv, hplen⟩
      step with sortedMap_len_spec _ octets32 octets32 p hpinv as ⟨n, hn⟩
      have hpe : (Std.ExtTreeMap.ofList (((xs.val.map guarantee).map (·.report)).map fun r =>
          (r.spec.packageHash.toList, r.spec.segmentRoot.toList)) : JAM.OctetDict) = hmap p := by
        rw [hp]; simp [guarantee, Function.comp_def]; rfl
      rw [hpe]
      have hlen : ((xs.val.map guarantee).map (·.report)).length = xs.val.length := by simp
      rw [hlen]
      split
      · rename_i hne
        have : ¬ (hmap p).size = xs.val.length := by
          simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, alloc.vec.Vec.len_val] at hne
          rw [hn] at hne; exact hne
        simp only [this, not_false_eq_true, ↓reduceIte]; simp [reportsResult, reportsError]
      rename_i heq
      have : (hmap p).size = xs.val.length := by
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, alloc.vec.Vec.len_val, not_not] at heq
        rw [hn] at heq; exact heq
      simp only [this, not_true_eq_false, ↓reduceIte]
      unfold second_pass
      step with second_pass_loop_spec ainst a g hA params i hi delta hd p hpinv (alloc.vec.Vec.deref xs)
        (by simpa using hall) 0#usize (by simp) as ⟨r2, hr2⟩
      simp only [h0, List.drop_zero, deref_val] at hr2
      have hrr : (reportsInput i g).recent.flatMap (·.reported.toList) = recentPairs i.recent.val := rfl
      have hrep : ((xs.val.map guarantee).map (·.report)) = (xs.val.map (·.report)).map workReport := by
        simp [guarantee, Function.comp_def]
      rw [hrr, hrep, ← hr2]
      rcases r2 with u | e2
      · simp only [unitResult]
        unfold post_rho
        step with post_rho_loop_spec i.slot rho xs 0#usize (by simp) (by
          simp only [h0, List.drop_zero]
          exact hpw.imp (fun h => Nat.ne_of_lt h)) as ⟨ρ', hρ'⟩
        simp only [h0, List.drop_zero] at hρ'
        simp only [reportsResult, reportsOutput, hρ']
        rfl
      · simp [unitResult, reportsResult]
    · simp [setRes, reportsResult]
  · simp only [Bool.not_eq_true] at hb1
    simp only [hb1, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    simp [reportsResult, reportsError]

/-- A `LookupAnchor` instance answering `b` for every context. -/
def anchorConst (b : Bool) : LookupAnchor Unit := ⟨fun _ _ => ok b⟩

/-- `AnchorRefines` is satisfiable: the constant instance refines the constant condition. -/
theorem anchorConst_refines (b : Bool) : AnchorRefines ((anchorConst b).known ()) (fun _ => b) := by
  intro x; simp [anchorConst]

/-- **`guarantees_spec` is not vacuous.** With jam-lean's Blake2b (`Bridge.model`), the proved
    `Zip215` Ed25519 over jam-lean's SHA-512 (`Bridge.sha512Inst`), jam-lean's closed-model crypto
    `JAM.crypto srs`, and a constant lookup-anchor condition, the Rust `guarantees` is jam-lean's for
    every input satisfying the type invariants. -/
theorem guarantees_model (srs : JamCrypto.Ring.Srs) (b : Bool) (params : jam_work.Params)
    (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : alloc.vec.Vec jam_codec.Guarantee)
    (hall : ∀ x ∈ xs.val, GuaranteeOk x) :
    guarantees (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit)
      (jam_ed25519.Zip215.Insts.Jam_ed25519EdVerify Bridge.sha512Inst) (anchorConst b) params () i
      delta rho xs ⦃ r =>
      reportsResult r = JAM.guarantees (paramsOf params) (JAM.crypto srs) (reportsInput i (fun _ => b))
        (accountsOf delta) (availAssignments rho.val) (xs.val.map guarantee) ⦄ :=
  guarantees_spec _ Bridge.hashRefines_model _ _ (Refines.JamEd25519.zip215_edVerifyRefines_model srs)
    _ () _ (anchorConst_refines b) params i hi delta hd rho xs hall

/-- `guarantees_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem guarantees_blake2b (srs : JamCrypto.Ring.Srs) (b : Bool) (params : jam_work.Params)
    (i : ReportsInput) (hi : InputInv i)
    (delta : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : AccountsInv delta)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : alloc.vec.Vec jam_codec.Guarantee)
    (hall : ∀ x ∈ xs.val, GuaranteeOk x) :
    guarantees jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256
      (jam_ed25519.Zip215.Insts.Jam_ed25519EdVerify Bridge.sha512Inst) (anchorConst b) params () i delta
      rho xs ⦃ r =>
      reportsResult r = JAM.guarantees (paramsOf params) (JAM.crypto srs) (reportsInput i (fun _ => b))
        (accountsOf delta) (availAssignments rho.val) (xs.val.map guarantee) ⦄ :=
  guarantees_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ _
    (Refines.JamEd25519.zip215_edVerifyRefines_model srs)
    _ () _ (anchorConst_refines b) params i hi delta hd rho xs hall

end Refines.JamReports
