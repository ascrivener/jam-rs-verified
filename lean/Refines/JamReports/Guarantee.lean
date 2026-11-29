import Refines.JamReports.Assign
import Bridge.EdVerify
import Bridge.Hash

/-! # Reports (`crates/jam-reports`): one guarantee's conditions (jam-lean `checkGuarantee`) -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Bridge.JamCollections Refines.JamCodec Refines.JamCollections

theorem X_GUARANTEE_bytes :
    (X_GUARANTEE.val.map fun b => UInt8.ofNat b.val) = JAM.Xguarantee := by
  rw [Spec.Reports.Xguarantee_eq]; unfold X_GUARANTEE; simp [Std.Array.make]

/-- The message a guarantor signs, $\mathsf{X}_G \frown \mathcal{H}(\mathcal{E}(r))$, for a Blake2b
    instance satisfying `HashRefines`, a report carrying its order invariants, and an encoding that
    fits in a `usize`. -/
@[step] theorem guarantee_message_spec {Hs : Type} (hinst : jam_shuffle.Hasher Hs)
    (hH : HashRefines hinst.hash256) (r : jam_codec.WorkReport) (hs : ReportSorted r)
    (hfit : (workReport r).encode.length ≤ Usize.max) :
    guarantee_message hinst r ⦃ m =>
      bytes m = JAM.Xguarantee ++ (JAM.Blake2b.hash256 ⟨(workReport r).encode.toArray⟩).toList ∧
      m.val.length = 45 ⦄ := by
  unfold guarantee_message
  step with workReport_encode_refines r hs.1 hs.2 (alloc.vec.Vec.new U8) (by simpa using hfit)
    as ⟨e, he⟩
  obtain ⟨h, hh, hhv⟩ := hH (alloc.vec.Vec.deref e)
  simp only [hh]
  step as ⟨s1, hs1⟩
  step as ⟨m, hm⟩
  step with encode_hash_spec h m (by rw [hm, hs1]; simp; scalar_tac) as ⟨m1, hm1⟩
  constructor
  · rw [hm1]
    have hm' : bytes m = JAM.Xguarantee := by
      rw [bytes_def, hm, hs1]; simp [Array.to_slice, X_GUARANTEE_bytes]
    rw [hm']
    congr 1
    have hd : byteArr (alloc.vec.Vec.deref e).val = ⟨(workReport r).encode.toArray⟩ := by
      have : (alloc.vec.Vec.deref e).val = e.val := by simp [alloc.vec.Vec.deref]
      rw [this, byteArr]; congr 1; rw [← bytes_def, he]; simp [bytes_def]
    rw [← hd, ← hhv, Spec.Codec.blob_eq]
    simp [byteArr, ablob]
  · have := bytes_length_of hm1
    simp [blob_ablob_length] at this
    rw [this, hm, hs1]; simp [Array.to_slice]

theorem credential_ordered_loop_spec (c : Slice jam_codec.Credential) (j : Usize) (hj1 : 1 ≤ j.val)
    (hj : j.val ≤ c.length + 1)
    (hpre : ∀ k (h : k + 1 < j.val) (h' : k + 1 < c.val.length),
      c.val[k].validator.val < c.val[k + 1].validator.val) :
    credential_ordered_loop c j ⦃ b => b = true ↔ ∀ k (h : k + 1 < c.val.length),
      c.val[k].validator.val < c.val[k + 1].validator.val ⦄ := by
  unfold credential_ordered_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨i1, hi1⟩
    step as ⟨c1, hc1⟩
    step as ⟨c2, hc2⟩
    split
    · rename_i hge
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall, not_lt]
      refine ⟨i1.val, by scalar_tac, ?_⟩
      have e : i1.val + 1 = j.val := by scalar_tac
      simp only [ge_iff_le, UScalar.le_equiv] at hge
      rw [hc1, hc2] at hge
      simp only [e]; exact hge
    · rename_i hlt2
      step as ⟨j1, hj1'⟩
      apply credential_ordered_loop_spec c j1 (by scalar_tac) (by scalar_tac)
      intro k hk hk'
      by_cases hkj : k + 1 < j.val
      · exact hpre k hkj hk'
      · have e : k = i1.val := by scalar_tac
        subst e
        simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt2
        rw [hc1, hc2] at hlt2
        have e2 : i1.val + 1 = j.val := by scalar_tac
        simp only [e2]; exact hlt2
  · simp only [WP.spec_ok, true_iff]
    intro k hk
    exact hpre k (by scalar_tac) hk
termination_by c.length + 1 - j.val
decreasing_by scalar_decr_tac

theorem credential_ordered_spec (c : Slice jam_codec.Credential) :
    credential_ordered c ⦃ b => b = JAM.orderedUniqByNat (·.1) (c.val.map credential) ⦄ := by
  unfold credential_ordered
  apply WP.spec_mono (credential_ordered_loop_spec c 1#usize (by simp) (by simp)
    (fun k h _ => by simp at h))
  intro b hb
  rw [Bool.eq_iff_iff, hb, Spec.Reports.orderedUniqByNat_iff]
  simp [credential]

theorem cores_ordered_loop_spec (c : Slice jam_codec.Guarantee) (j : Usize) (hj1 : 1 ≤ j.val)
    (hj : j.val ≤ c.length + 1)
    (hpre : ∀ k (h : k + 1 < j.val) (h' : k + 1 < c.val.length),
      c.val[k].report.core.val < c.val[k + 1].report.core.val) :
    cores_ordered_loop c j ⦃ b => b = true ↔ ∀ k (h : k + 1 < c.val.length),
      c.val[k].report.core.val < c.val[k + 1].report.core.val ⦄ := by
  unfold cores_ordered_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨i1, hi1⟩
    step as ⟨c1, hc1⟩
    step as ⟨c2, hc2⟩
    split
    · rename_i hge
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_forall, not_lt]
      refine ⟨i1.val, by scalar_tac, ?_⟩
      have e : i1.val + 1 = j.val := by scalar_tac
      simp only [ge_iff_le, UScalar.le_equiv] at hge
      rw [hc1, hc2] at hge
      simp only [e]; exact hge
    · rename_i hlt2
      step as ⟨j1, hj1'⟩
      apply cores_ordered_loop_spec c j1 (by scalar_tac) (by scalar_tac)
      intro k hk hk'
      by_cases hkj : k + 1 < j.val
      · exact hpre k hkj hk'
      · have e : k = i1.val := by scalar_tac
        subst e
        simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt2
        rw [hc1, hc2] at hlt2
        have e2 : i1.val + 1 = j.val := by scalar_tac
        simp only [e2]; exact hlt2
  · simp only [WP.spec_ok, true_iff]
    intro k hk
    exact hpre k (by scalar_tac) hk
termination_by c.length + 1 - j.val
decreasing_by scalar_decr_tac

theorem cores_ordered_spec (c : Slice jam_codec.Guarantee) :
    cores_ordered c ⦃ b => b = JAM.orderedUniqByNat (·.report.core) (c.val.map guarantee) ⦄ := by
  unfold cores_ordered
  apply WP.spec_mono (cores_ordered_loop_spec c 1#usize (by simp) (by simp)
    (fun k h _ => by simp at h))
  intro b hb
  rw [Bool.eq_iff_iff, hb, Spec.Reports.orderedUniqByNat_iff]
  simp [guarantee, workReport]

@[simp] theorem cast_usize_u16 (x : U16) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hmax; rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  simp at *
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega

@[simp] theorem cast_u64_u16 (x : U16) : (UScalar.cast .U64 x).val = x.val := by
  have := x.hmax; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; simp at *; omega

theorem hash_eq_loop_spec' (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32)
    (hpre : ∀ j (hj : j < i.val), a.val[j]'(by scalar_tac) = b.val[j]'(by scalar_tac)) :
    jam_reports.hash_eq_loop a b i ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold jam_reports.hash_eq_loop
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

@[step] theorem hash_eq_spec' (a b : Std.Array U8 32#usize) :
    jam_reports.hash_eq a b ⦃ r => r = (hashList a == hashList b) ⦄ := by
  unfold jam_reports.hash_eq
  have := hash_eq_loop_spec' a b 0#usize (by simp) (fun j hj => by simp at hj)
  apply WP.spec_mono this
  intro r hr
  rw [Bool.eq_iff_iff, hr, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, fun h => hashList_injective h⟩

/-- A Rust keys result as jam-lean's. -/
def keysRes : core.result.Result (alloc.vec.Vec (Std.Array U8 32#usize)) ReportsError →
    Except JAM.ReportsError (List (List UInt8))
  | .Ok ks => .ok (ks.val.map octets32)
  | .Err e => .error (reportsError e)

theorem octets32_null_ne (k : Std.Array U8 32#usize) (a : Std.Array U8 32#usize)
    (ha : octets32 a = JAM.nullEdKey) : (hashList k == hashList a) = (octets32 k == JAM.nullEdKey) := by
  rw [← ha, ← octets32_eq, ← octets32_eq]

theorem check_credentials_loop_spec {E : Type} (einst : jam_ed25519.EdVerify E) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (i : ReportsInput) (g : JAM.RefineContext → Bool)
    (m : assign.Assignments) (A : JAM.Assignments) (hA : AssignAgrees m A) (r : jam_codec.WorkReport)
    (msg : Slice U8) (h : List UInt8) (hmsg : sbytes msg = JAM.Xguarantee ++ h) (hml : msg.length = 45)
    (cs : Slice jam_codec.Credential) (ks : alloc.vec.Vec (Std.Array U8 32#usize)) (j : Usize)
    (hj : j.val ≤ cs.length) (hks : ks.length = j.val) :
    check_credentials_loop einst i m r msg cs ks j ⦃ res =>
      keysRes res = (((cs.val.drop j.val).map credential).mapM
        (Spec.Reports.credCheck c (reportsInput i g) A (workReport r) h)).map
          (ks.val.map octets32 ++ ·) ⦄ := by
  unfold check_credentials_loop
  dsimp only
  have hkl : A.keys.length = m.keys.val.length := by rw [← hA.2, List.length_map]
  split
  · rename_i hlt
    step as ⟨c1, hc1⟩
    have hd : (cs.val.drop j.val).map credential =
        credential c1 :: (cs.val.drop (j.val + 1)).map credential := by
      rw [List.drop_eq_getElem_cons (l := cs.val) (i := j.val) (by scalar_tac), hc1]; rfl
    rw [hd, List.mapM_cons, Spec.Reports.credCheck_eq]
    simp only [credential]
    step as ⟨v, hv⟩
    have hvv : v.val = c1.validator.val := by rw [hv, cast_usize_u16]
    split
    · rename_i hge
      have : ¬ c1.validator.val < A.keys.length := by
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, vec_length] at hge; omega
      simp only [this, not_false_eq_true, ↓reduceIte, WP.spec_ok, keysRes, reportsError]; rfl
    · rename_i hlt2
      have hvk : c1.validator.val < A.keys.length := by
        simp only [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val, not_le, vec_length] at hlt2; omega
      simp only [hvk, not_true_eq_false, ↓reduceIte]
      apply Aeneas.Std.WP.spec_bind (Pₘ := fun vc : U64 => vc.val = A.cores.getD c1.validator.val 0)
      · split
        · rename_i hc
          step as ⟨vc, hvc⟩
          rw [hvc, ← hA.1, nats, List.getD_eq_getElem _ _ (by simp; scalar_tac)]
          simp [hvv]
        · rename_i hc
          simp only [WP.spec_ok]
          rw [← hA.1, nats, List.getD_eq_default _ _ (by simp at hc ⊢; scalar_tac)]
          rfl
      intro vc hvc
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = r.core.val := by rw [hi4, cast_u64_u16]
      split
      · rename_i hne
        have : ¬ A.cores.getD c1.validator.val 0 = (workReport r).core := by
          simp only [bne_iff_ne, ne_eq] at hne
          intro e; apply hne; apply UScalar.eq_of_val_eq; rw [hvc, hi4v, e]; rfl
        simp only [this, not_false_eq_true, ↓reduceIte, WP.spec_ok, keysRes, reportsError]; rfl
      · rename_i heq
        have hce : A.cores.getD c1.validator.val 0 = (workReport r).core := by
          simp only [bne_iff_ne, ne_eq, not_not] at heq
          rw [← hvc, heq, hi4v]; rfl
        simp only [hce, not_true_eq_false, ↓reduceIte]
        step as ⟨i5, hi5⟩
        step as ⟨i7, hi7⟩
        have hi5v : i5.val = r.core.val := by rw [hi5, cast_usize_u16]
        have hact : (reportsInput i g).activeEd.length = i.active_ed.val.length := by
          simp [reportsInput]
        split
        · rename_i hge
          have : ¬ (workReport r).core < (reportsInput i g).activeEd.length / 3 := by
            simp only [ge_iff_le, UScalar.le_equiv] at hge
            simp only [workReport, hact]; rw [hi7] at hge; simp at hge; omega
          simp only [this, not_false_eq_true, ↓reduceIte, WP.spec_ok, keysRes, reportsError]; rfl
        · rename_i hlt3
          have hcore : (workReport r).core < (reportsInput i g).activeEd.length / 3 := by
            simp only [ge_iff_le, UScalar.le_equiv, not_le] at hlt3
            simp only [workReport, hact]; rw [hi7] at hlt3; simp at hlt3; omega
          simp only [hcore, not_true_eq_false, ↓reduceIte]
          step as ⟨k, hk⟩
          have hkey : A.keys.getD c1.validator.val [] = octets32 k := by
            rw [← hA.2, List.getD_eq_getElem _ _ (by simp; omega)]
            simp [hk, hvv]
          simp only [hkey]
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          rw [octets32_null_ne k a ha] at hb
          split
          · rename_i hb1
            rw [hb1] at hb
            simp only [← hb, ↓reduceIte, WP.spec_ok, keysRes, reportsError]; rfl
          · rename_i hb1
            simp only [Bool.not_eq_true] at hb1
            rw [hb1] at hb
            simp only [← hb, Bool.false_eq_true, ↓reduceIte]
            step as ⟨s, hs⟩
            step as ⟨s1, hs1⟩
            step with hE s msg s1 (by scalar_tac) as ⟨b1, hb1'⟩
            have e1 : sbytes s = octets32 k := by simp [hs, octets32, Array.to_slice]
            have e2 : sbytes s1 = (ablob c1.signature).toList := by simp [hs1, ablob, Array.to_slice]
            rw [e1, hmsg, e2] at hb1'
            split
            · rename_i hv1
              rw [hv1] at hb1'
              simp only [← hb1', not_true_eq_false, ↓reduceIte]
              have hcap : ks.length < Usize.max := by
                have := cs.property; simp only [slice_length] at hj; scalar_tac
              step as ⟨ks1, hks1⟩
              step as ⟨j1, hj1⟩
              step with check_credentials_loop_spec einst c hE i g m A hA r msg h hmsg hml cs ks1 j1
                (by scalar_tac) (by simp [hks1, hks, hj1]) as ⟨res, hres⟩
              rw [hres, hks1, hj1]
              cases hm : List.mapM (Spec.Reports.credCheck c (reportsInput i g) A (workReport r) h)
                  (List.map credential (List.drop (j.val + 1) cs.val)) with
              | error e => rfl
              | ok l =>
                simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                  List.singleton_append]
                rfl
            · rename_i hv1
              simp only [Bool.not_eq_true] at hv1
              rw [hv1] at hb1'
              simp only [← hb1', Bool.false_eq_true, not_false_eq_true, ↓reduceIte, WP.spec_ok, keysRes,
                reportsError]; rfl
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp only [keysRes, Except.map, List.map_nil, List.mapM_nil, pure, Except.pure, List.append_nil]
termination_by cs.length - j.val
decreasing_by scalar_decr_tac

end Refines.JamReports
