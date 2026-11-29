import Refines.JamRing.Srs
import Refines.JamBls12381.Msm

/-! # The ring root (`crates/jam-ring/src/root.rs`) against jam-lean's `Ring.root`

**`ring_root_spec`**: for an SRS `S` representing jam-lean's `s` (`SrsRepr`) and any keys (32 octets
each), `root::root S keys` returns the octets of jam-lean's
`Ring.root s (keysetSize domain081) keys (Consts.v081 .vectors)`: the closed model's `bsRingRoot`
(GP v0.8.1, domain 2048). With `root_withSelectors` (Spec) it also holds for an SRS with selectors
precomputed by `Ring.withSelectors`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Refines.JamBls12381 Spec.Ring Bridge

theorem keyset_size_spec (dom : Usize) (hd : 257 ≤ dom.val) :
    root.keyset_size dom ⦃ r => r.val = JamCrypto.Ring.keysetSize dom.val ⦄ := by
  unfold root.keyset_size
  have hsb : root.SCALAR_BITS.val = 253 := by unfold root.SCALAR_BITS; rfl
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨r, hr⟩
  rw [hr, hi1, hi, hsb, keysetSize_eq]

theorem next_pow2_loop_spec (m p n i : Usize) (hm : m.val ≤ 2 ^ 30) (hp : p.val ≤ 2 ^ 31) (hpm : p.val < 2 * m.val ∨ p.val = 1)
    (hi : i.val ≤ n.val) :
    root.next_pow2_loop m p n i ⦃ r => r.val = (fun q => if q < m.val then 2 * q else q)^[n.val - i.val] p.val ⦄ := by
  unfold root.next_pow2_loop
  have hmx := umax
  split
  · have hin : i.val < n.val := by scalar_tac
    have hit : n.val - i.val = (n.val - (i.val + 1)) + 1 := by omega
    by_cases hpm' : p.val < m.val
    · have : p < m := hpm'
      simp only [this, ↓reduceIte]
      step as ⟨p1, hp1⟩
      step as ⟨i1, hi1⟩
      have := next_pow2_loop_spec m p1 n i1 hm (by omega) (by omega) (by scalar_tac)
      rw [hit, Function.iterate_succ_apply, hi1, hp1] at *
      simpa [hpm', Nat.mul_comm] using this
    · have : ¬ p < m := hpm'
      simp only [this, ↓reduceIte, Std.bind_ok]
      step as ⟨i1, hi1⟩
      have := next_pow2_loop_spec m p n i1 hm hp hpm (by scalar_tac)
      rw [hit, Function.iterate_succ_apply, hi1] at *
      simpa [hpm'] using this
  · simp only [WP.spec_ok]
    have : n.val - i.val = 0 := by scalar_tac
    rw [this]; rfl
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem next_pow2_spec (m : Usize) (hm : m.val ≤ 2 ^ 30) :
    root.next_pow2 m ⦃ r => r.val = JamCrypto.Ring.nextPow2 m.val ⦄ := by
  unfold root.next_pow2
  rw [nextPow2_eq]
  step with log2_spec m as ⟨l, hl⟩
  have : l.val ≤ 30 := by
    rw [hl]; rcases Nat.eq_zero_or_pos m.val with h | h
    · rw [h]; simp
    · have := (Nat.log2_lt (by omega)).mpr (show m.val < 2 ^ 31 by omega); omega
  step as ⟨n, hn⟩
  have := next_pow2_loop_spec m 1#usize n 0#usize hm (by simp) (Or.inr rfl) (by simp)
  rw [hn, hl] at this
  simpa using this

theorem domain_size_spec (n : Usize) (hn : n.val + 257 ≤ 2 ^ 30) :
    root.domain_size n ⦃ r => r.val = JamCrypto.Ring.domainSize n.val ⦄ := by
  unfold root.domain_size
  have hsb : root.SCALAR_BITS.val = 253 := by unfold root.SCALAR_BITS; rfl
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with next_pow2_spec i1 (by rw [hi1, hi, hsb]; omega) as ⟨r, hr⟩
  rw [hr, hi1, hi, hsb, domainSize_eq]

theorem cc_loop_spec (c : alloc.vec.Vec fr.Fr) (C : Array Nat) (hC : FrVec c.val C)
    (ks : alloc.vec.Vec (Std.Array U64 4#usize)) (i : Usize) (hi : i.val ≤ C.size)
    (hks : ks.val.map (fun s => limbsVal s.val) = C.toList.take i.val) :
    root.commit_column_loop c ks i ⦃ r => r.val.map (fun s => limbsVal s.val) = C.toList ⦄ := by
  unfold root.commit_column_loop
  have hcl : c.val.length = C.size := hC.1
  simp only []
  split
  · have hic : i.val < C.size := by scalar_tac
    step as ⟨f, hf⟩
    have hf' : FrRepr f C[i.val]! := by rw [hf]; exact frVec_get hC i.val (by omega)
    step with fr_to_int_spec hf' as ⟨a, ha⟩
    have hkl : ks.length < Usize.max := by
      simp only [alloc.vec.Vec.length]
      have := congrArg List.length hks; simp at this; scalar_tac
    step with alloc.vec.Vec.push_spec ks a hkl as ⟨ks1, hks1⟩
    step as ⟨i2, hi2⟩
    apply cc_loop_spec c C hC ks1 i2 (by scalar_tac)
    rw [hks1, hi2, List.map_append, hks, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
    simp [ha, getElem!_pos C i.val hic]
  · simp only [WP.spec_ok]
    have : i.val = C.size := by scalar_tac
    rw [hks, this]; simp
termination_by C.size - i.val
decreasing_by scalar_decr_tac

/-- The KZG commitment of a column, compressed: jam-lean's `Ring.commitColumn`. -/
theorem commit_column_spec (S : srs.Srs) (s : JamCrypto.Ring.Srs) (hS : SrsRepr S s)
    (evals : Slice fr.Fr) (E : Array Nat) (hE : FrVec evals.val E) (hn : evals.length < 2 ^ 30)
    (hn0 : 0 < evals.length) (hn16 : evals.length ≤ 2 ^ 16) :
    root.commit_column S evals ⦃ c => abytes c = JamCrypto.Ring.commitColumn s E ⦄ := by
  unfold root.commit_column
  rw [commitColumn_eq]
  step with interpolate_spec evals E hE hn hn0 as ⟨c, hc⟩
  step with cc_loop_spec c _ hc (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨ks, hks⟩
  have hisz : (JamCrypto.Ring.interpolate E).size = E.size := by
    rw [interpolate_eq, Array.size_map, ntt_eq, (stage_iter _ _ _ _).2]; simp [permStep_size]
  step with msm_spec (alloc.vec.Vec.deref S.g1) (alloc.vec.Vec.deref ks) s.g1 (JamCrypto.Ring.interpolate E)
    (by rw [deref_val]; exact hS.1) (by rw [deref_val]; exact hks)
    (by have := congrArg List.length hks; simp at this
        refine le_trans (Nat.min_le_right _ _) ?_
        simp only [Slice.length, deref_val]; rw [this, hisz, ← hE.1]; exact hn16) as ⟨j, hj⟩
  step with Refines.JamBls12381.to_aff_spec hj as ⟨a, ha⟩
  exact Refines.JamBls12381.compress_spec ha

/-- The doubling iteration of `blindingMultiples`. -/
def bmIt (s : Array JamCrypto.Ring.Curve.Ext × JamCrypto.Ring.Curve.Ext) :
    Array JamCrypto.Ring.Curve.Ext × JamCrypto.Ring.Curve.Ext := (s.1.push s.2, JamCrypto.Ring.Curve.dblE s.2)

theorem bmIt_size (n : Nat) (h : JamCrypto.Ring.Curve.Ext) : (bmIt^[n] (#[], h)).1.size = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simp [bmIt, ih]

theorem bm_loop_spec (ps : alloc.vec.Vec curve.Ext) (e : curve.Ext) (H : JamCrypto.Ring.Curve.Ext) (i : Usize)
    (hi : i.val ≤ 253) (hps : VRel CExt ps.val (bmIt^[i.val] (#[], H)).1) (he : CExt e (bmIt^[i.val] (#[], H)).2) :
    root.blinding_multiples_loop ps e i ⦃ r => VRel CExt r.val (bmIt^[253] (#[], H)).1 ⦄ := by
  unfold root.blinding_multiples_loop
  have hsb : root.SCALAR_BITS.val = 253 := by unfold root.SCALAR_BITS; rfl
  split
  · have hpl : ps.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; rw [hps.1, bmIt_size]; scalar_tac
    step with alloc.vec.Vec.push_spec ps e hpl as ⟨ps1, hps1⟩
    step with dbl_e_spec he as ⟨e1, he1⟩
    step as ⟨i1, hi1⟩
    apply bm_loop_spec ps1 e1 H i1 (by scalar_tac)
    · rw [hi1, Function.iterate_succ_apply', hps1]; exact vrel_push hps he
    · rw [hi1, Function.iterate_succ_apply']; exact he1
  · simp only [WP.spec_ok]
    have : i.val = 253 := by scalar_tac
    rw [this] at hps; exact hps
termination_by 253 - i.val
decreasing_by scalar_decr_tac

/-- $H, 2H, \dots, 2^{252} H$: jam-lean's `Ring.blindingMultiples`. -/
theorem blinding_multiples_spec (h : curve.Aff) (k : JamCrypto.Ring.Consts) (hh : CAff h k.blinding) :
    root.blinding_multiples h ⦃ r => VRel CAff r.val (JamCrypto.Ring.blindingMultiples k) ⦄ := by
  unfold root.blinding_multiples
  rw [blindingMultiples_eq, scalarBits_eq]
  step with to_ext_spec hh as ⟨e, he⟩
  step with bm_loop_spec (alloc.vec.Vec.new curve.Ext) e _ 0#usize (by simp) (by simpa using vrel_nil CExt)
    (by simpa using he) as ⟨ps, hps⟩
  exact normalize_spec (alloc.vec.Vec.deref ps) _ (by rw [deref_val]; exact hps)

theorem sel_loop_spec (dom ks : Usize) (v : alloc.vec.Vec fr.Fr) (i : Usize) (hi : i.val ≤ dom.val)
    (hks : ks.val ≤ dom.val)
    (hv : VPre FrRepr v.val (Array.replicate ks.val 1 ++ Array.replicate (dom.val - ks.val) 0))
    (hvl : v.val.length = i.val) :
    root.selector_column_loop dom ks v i ⦃ r =>
      FrVec r.val (Array.replicate ks.val 1 ++ Array.replicate (dom.val - ks.val) 0) ⦄ := by
  unfold root.selector_column_loop
  have hsz : (Array.replicate ks.val 1 ++ Array.replicate (dom.val - ks.val) 0).size = dom.val := by simp; omega
  split
  · have hid : i.val < dom.val := by scalar_tac
    have hpl : v.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    split
    · have hik : i.val < ks.val := by scalar_tac
      step with fr_one_spec as ⟨f, hf⟩
      step with alloc.vec.Vec.push_spec v f hpl as ⟨v1, hv1⟩
      step as ⟨i1, hi1⟩
      apply sel_loop_spec dom ks v1 i1 (by scalar_tac) hks _ (by rw [hv1]; simp [hvl, hi1])
      rw [hv1]; refine vpre_push hv (by rw [hvl, hsz]; exact hid) ?_
      rw [hvl, getElem!_pos _ i.val (by rw [hsz]; exact hid), Array.getElem_append_left (by simp; exact hik)]
      simpa using hf
    · have hik : ¬ i.val < ks.val := by scalar_tac
      step with fr_zero_spec as ⟨f, hf⟩
      step with alloc.vec.Vec.push_spec v f hpl as ⟨v1, hv1⟩
      step as ⟨i1, hi1⟩
      apply sel_loop_spec dom ks v1 i1 (by scalar_tac) hks _ (by rw [hv1]; simp [hvl, hi1])
      rw [hv1]; refine vpre_push hv (by rw [hvl, hsz]; exact hid) ?_
      rw [hvl, getElem!_pos _ i.val (by rw [hsz]; exact hid), Array.getElem_append_right (by simp; omega)]
      simpa using hf
  · simp only [WP.spec_ok]
    have : i.val = dom.val := by scalar_tac
    exact vpre_full hv (by rw [hvl, this, hsz])
termination_by dom.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The selector column: jam-lean's `Ring.selectorColumn`. -/
theorem selector_column_spec (dom : Usize) (hd : 257 ≤ dom.val) :
    root.selector_column dom ⦃ r => FrVec r.val (JamCrypto.Ring.selectorColumn dom.val) ⦄ := by
  unfold root.selector_column
  rw [selectorColumn_eq]
  step with keyset_size_spec dom hd as ⟨ks, hks⟩
  rw [← hks]
  exact sel_loop_spec dom ks (alloc.vec.Vec.new fr.Fr) 0#usize (by simp)
    (by rw [hks, keysetSize_eq]; omega) ⟨by simp, fun i h => absurd h (by simp)⟩ (by simp)

theorem normalize_size (ps : Array JamCrypto.Ring.Curve.Ext) : (JamCrypto.Ring.Curve.normalize ps).size = ps.size := by
  rw [Curve.normalize_eq]; simp [batchInv_size]

theorem bm_size (k : JamCrypto.Ring.Consts) : (JamCrypto.Ring.blindingMultiples k).size = 253 := by
  rw [blindingMultiples_eq, normalize_size, scalarBits_eq]
  exact bmIt_size 253 _

/-- The decoded keys, the padding point for those that do not decode. -/
def keyPts (keys : List (Std.Array U8 32#usize)) (k : JamCrypto.Ring.Consts) : List JamCrypto.Ring.Curve.Aff :=
  (keys.map abytes).map fun key => (JamCrypto.Ring.Curve.decode key).getD k.padding

theorem pc_loop0_spec (keys : Slice (Std.Array U8 32#usize)) (k : JamCrypto.Ring.Consts) (pad : curve.Aff)
    (hpad : CAff pad k.padding) (nk : Usize) (hnk : nk.val ≤ keys.length) (T : Array JamCrypto.Ring.Curve.Aff)
    (hT : ∀ i < nk.val, T[i]! = (keyPts keys.val k)[i]!) (hTs : nk.val ≤ T.size)
    (pts : alloc.vec.Vec curve.Aff) (i : Usize) (hi : i.val ≤ nk.val)
    (hp : VPre CAff pts.val T) (hpl : pts.val.length = i.val) :
    root.points_column_loop0 keys pad nk pts i ⦃ r => VPre CAff r.val T ∧ r.val.length = nk.val ⦄ := by
  unfold root.points_column_loop0
  split
  · have hin : i.val < nk.val := by scalar_tac
    step as ⟨a, ha⟩
    step with decode_spec a as ⟨o, ho⟩
    have hpl' : pts.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    have hTi : T[i.val]! = (JamCrypto.Ring.Curve.decode (abytes a)).getD k.padding := by
      have hkl : keys.val.length = keys.length := rfl
      rw [hT i.val hin, keyPts, getElem!_pos _ i.val (by simp; omega)]
      simp [ha]
    rw [← hpl] at hTi
    generalize JamCrypto.Ring.Curve.decode (abytes a) = D at ho hTi
    cases o with
    | none =>
      cases D with
      | some _ => simp [OptCAff] at ho
      | none =>
        simp only []
        step with alloc.vec.Vec.push_spec pts pad hpl' as ⟨pts1, hpts1⟩
        step as ⟨i1, hi1⟩
        apply pc_loop0_spec keys k pad hpad nk hnk T hT hTs pts1 i1 (by scalar_tac)
        · rw [hpts1]; exact vpre_push hp (by omega) (by rw [hTi]; exact hpad)
        · rw [hpts1]; simp [hpl, hi1]
    | some P =>
      cases D with
      | none => simp [OptCAff] at ho
      | some p =>
        simp only [OptCAff] at ho
        simp only []
        step with alloc.vec.Vec.push_spec pts P hpl' as ⟨pts1, hpts1⟩
        step as ⟨i1, hi1⟩
        apply pc_loop0_spec keys k pad hpad nk hnk T hT hTs pts1 i1 (by scalar_tac)
        · rw [hpts1]; exact vpre_push hp (by omega) (by rw [hTi]; exact ho)
        · rw [hpts1]; simp [hpl, hi1]
  · simp only [WP.spec_ok]
    have : i.val = nk.val := by scalar_tac
    exact ⟨hp, by rw [hpl, this]⟩
termination_by nk.val - i.val
decreasing_by all_goals scalar_decr_tac

theorem pc_loop1_spec (pad : curve.Aff) (P : JamCrypto.Ring.Curve.Aff) (hpad : CAff pad P) (ks : Usize)
    (T : Array JamCrypto.Ring.Curve.Aff) (pts : alloc.vec.Vec curve.Aff) (j : Usize) (hj : j.val ≤ ks.val)
    (hTs : ks.val ≤ T.size) (hT : ∀ i, j.val ≤ i → i < ks.val → T[i]! = P)
    (hp : VPre CAff pts.val T) (hpl : pts.val.length = j.val) :
    root.points_column_loop1 pad ks pts j ⦃ r => VPre CAff r.val T ∧ r.val.length = ks.val ⦄ := by
  unfold root.points_column_loop1
  split
  · have hjk : j.val < ks.val := by scalar_tac
    have hpl' : pts.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec pts pad hpl' as ⟨pts1, hpts1⟩
    step as ⟨j1, hj1⟩
    apply pc_loop1_spec pad P hpad ks T pts1 j1 (by scalar_tac) hTs (fun i h1 h2 => hT i (by omega) h2)
    · rw [hpts1]; exact vpre_push hp (by omega) (by rw [hpl, hT j.val (le_refl _) hjk]; exact hpad)
    · rw [hpts1]; simp [hpl, hj1]
  · simp only [WP.spec_ok]
    have : j.val = ks.val := by scalar_tac
    exact ⟨hp, by rw [hpl, this]⟩
termination_by ks.val - j.val
decreasing_by scalar_decr_tac

theorem pc_loop2_spec (pts bm : alloc.vec.Vec curve.Aff) (BM : Array JamCrypto.Ring.Curve.Aff) (hbm : VRel CAff bm.val BM)
    (T : Array JamCrypto.Ring.Curve.Aff) (off : Nat) (hTs : T.size = off + BM.size)
    (hT : ∀ i < BM.size, T[off + i]! = BM[i]!) (k : Usize) (hk : k.val ≤ BM.size)
    (hp : VPre CAff pts.val T) (hpl : pts.val.length = off + k.val) (hmax : off + BM.size ≤ Usize.max) :
    root.points_column_loop2 pts bm k ⦃ r => VRel CAff r.val T ⦄ := by
  unfold root.points_column_loop2
  have hbl : bm.val.length = BM.size := hbm.1
  simp only []
  split
  · have hkb : k.val < BM.size := by scalar_tac
    step as ⟨a, ha⟩
    have hpl' : pts.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec pts a hpl' as ⟨pts1, hpts1⟩
    step as ⟨k1, hk1⟩
    apply pc_loop2_spec pts1 bm BM hbm T off hTs hT k1 (by scalar_tac) _ (by rw [hpts1]; simp [hpl, hk1]; ring) hmax
    rw [hpts1]; refine vpre_push hp (by omega) ?_
    rw [hpl, hT k.val hkb, ha]
    have := hbm.2 k.val (by omega); exact this
  · simp only [WP.spec_ok]
    have : k.val = BM.size := by scalar_tac
    exact vpre_full hp (by rw [hpl, this, hTs])
termination_by BM.size - k.val
decreasing_by scalar_decr_tac

section
variable (KL : List JamCrypto.Ring.Curve.Aff) (ks : Nat) (pad : JamCrypto.Ring.Curve.Aff)
  (BM : Array JamCrypto.Ring.Curve.Aff)

theorem pcol_size : ((KL.take ks).toArray ++ Array.replicate (ks - (KL.take ks).length) pad ++ BM).size = ks + BM.size := by
  simp; omega

theorem pcol_key (i : Nat) (hi : i < min KL.length ks) :
    ((KL.take ks).toArray ++ Array.replicate (ks - (KL.take ks).length) pad ++ BM)[i]! = KL[i]! := by
  have h1 : i < KL.length := by omega
  rw [getElem!_pos _ i (by simp; omega), Array.getElem_append_left (by simp; omega),
    Array.getElem_append_left (by simp; omega), getElem!_pos KL i h1]
  try simp

theorem pcol_pad (i : Nat) (h1 : min KL.length ks ≤ i) (h2 : i < ks) :
    ((KL.take ks).toArray ++ Array.replicate (ks - (KL.take ks).length) pad ++ BM)[i]! = pad := by
  rw [getElem!_pos _ i (by simp; omega), Array.getElem_append_left (by simp; omega),
    Array.getElem_append_right (by simp; omega)]
  try simp

theorem pcol_bm (i : Nat) (hi : i < BM.size) :
    ((KL.take ks).toArray ++ Array.replicate (ks - (KL.take ks).length) pad ++ BM)[ks + i]! = BM[i]! := by
  have hs : ((KL.take ks).toArray ++ Array.replicate (ks - (KL.take ks).length) pad).size = ks := by
    simp only [Array.size_append, List.size_toArray, Array.size_replicate, List.length_take]; omega
  rw [getElem!_pos _ (ks + i) (by rw [Array.size_append, hs]; omega),
    Array.getElem_append_right (by rw [hs]; omega), getElem!_pos BM i hi]
  simp only [hs, Nat.add_sub_cancel_left]
end

/-- The points column of the decoded keys: jam-lean's `Ring.pointsColumn`. -/
theorem points_column_spec (dom : Usize) (hd : 257 ≤ dom.val) (hd2 : dom.val ≤ 2 ^ 30)
    (keys : Slice (Std.Array U8 32#usize)) (pad h : curve.Aff)
    (k : JamCrypto.Ring.Consts) (hpad : CAff pad k.padding) (hh : CAff h k.blinding) :
    root.points_column dom keys pad h ⦃ r =>
      VRel CAff r.val (JamCrypto.Ring.pointsColumn dom.val (keyPts keys.val k) k) ⦄ := by
  unfold root.points_column
  rw [pointsColumn_eq]
  have hKL : (keyPts keys.val k).length = keys.length := by show _ = keys.val.length; simp [keyPts]
  step with keyset_size_spec dom hd as ⟨ks, hks⟩
  rw [← hks]
  have hksv : ks.val = dom.val - 257 := by rw [hks, keysetSize_eq]; omega
  have hnk : (if Slice.len keys < ks then ok (Slice.len keys) else ok ks) ⦃ n => n.val = min keys.length ks.val ⦄ := by
    split
    · rename_i h; have : keys.length < ks.val := by simpa using h
      simp only [WP.spec_ok, Slice.len_val]; omega
    · rename_i h; have : ¬ keys.length < ks.val := by simpa using h
      simp only [WP.spec_ok]; omega
  step with hnk as ⟨nk, hnkv⟩
  generalize hT : ((keyPts keys.val k).take ks.val).toArray ++
    Array.replicate (ks.val - ((keyPts keys.val k).take ks.val).length) k.padding ++ JamCrypto.Ring.blindingMultiples k = T
  have hTs : T.size = ks.val + 253 := by rw [← hT, pcol_size, bm_size]
  step with pc_loop0_spec keys k pad hpad nk (by omega) T
    (fun i hi => by rw [← hT]; exact pcol_key _ _ _ _ i (by rw [hKL]; omega)) (by omega)
    (alloc.vec.Vec.new curve.Aff) 0#usize (by simp) ⟨by simp, fun i h => absurd h (by simp)⟩ (by simp)
    as ⟨pts, hp, hpl⟩
  step with pc_loop1_spec pad k.padding hpad ks T pts nk (by omega) (by omega)
    (fun i h1 h2 => by rw [← hT]; exact pcol_pad _ _ _ _ i (by rw [hKL]; omega) h2) hp hpl as ⟨pts1, hp1, hpl1⟩
  step with blinding_multiples_spec h k hh as ⟨bm, hbm⟩
  exact pc_loop2_spec pts1 bm _ hbm T ks.val (by rw [hTs, bm_size])
    (fun i hi => by rw [← hT]; exact pcol_bm _ _ _ _ i hi) 0#usize (by simp) hp1 (by simp [hpl1])
    (by rw [bm_size]; have := umax; omega)

theorem cp_loop2_spec (cx : Std.Array U8 48#usize) (out : alloc.vec.Vec U8) (k : Usize) (hk : k.val ≤ 48)
    (pre : List U8) (hol : pre.length + 48 ≤ Usize.max) (hout : out.val = pre ++ cx.val.take k.val) :
    root.commit_points_loop2 cx out k ⦃ r => r.val = pre ++ cx.val ⦄ := by
  unfold root.commit_points_loop2
  have hcl : cx.val.length = 48 := by simp
  split
  · have hk48 : k.val < 48 := by scalar_tac
    step as ⟨b, hb⟩
    have hpl : out.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; rw [hout]; simp; omega
    step with alloc.vec.Vec.push_spec out b hpl as ⟨out1, hout1⟩
    step as ⟨k1, hk1⟩
    apply cp_loop2_spec cx out1 k1 (by scalar_tac) pre hol
    rw [hout1, hout, hk1, List.take_add_one, List.getElem?_eq_getElem (by omega), hb]; simp
  · simp only [WP.spec_ok]
    have : k.val = 48 := by scalar_tac
    rw [hout, this, List.take_of_length_le (by omega)]
termination_by 48 - k.val
decreasing_by scalar_decr_tac

theorem cp_loop3_spec (cx : Std.Array U8 48#usize) (out : alloc.vec.Vec U8) (k : Usize) (hk : k.val ≤ 48)
    (pre : List U8) (hol : pre.length + 48 ≤ Usize.max) (hout : out.val = pre ++ cx.val.take k.val) :
    root.commit_points_loop3 cx out k ⦃ r => r.val = pre ++ cx.val ⦄ := by
  unfold root.commit_points_loop3
  have hcl : cx.val.length = 48 := by simp
  split
  · have hk48 : k.val < 48 := by scalar_tac
    step as ⟨b, hb⟩
    have hpl : out.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; rw [hout]; simp; omega
    step with alloc.vec.Vec.push_spec out b hpl as ⟨out1, hout1⟩
    step as ⟨k1, hk1⟩
    apply cp_loop3_spec cx out1 k1 (by scalar_tac) pre hol
    rw [hout1, hout, hk1, List.take_add_one, List.getElem?_eq_getElem (by omega), hb]; simp
  · simp only [WP.spec_ok]
    have : k.val = 48 := by scalar_tac
    rw [hout, this, List.take_of_length_le (by omega)]
termination_by 48 - k.val
decreasing_by scalar_decr_tac

theorem cp_loop4_spec (cx : Std.Array U8 48#usize) (out : alloc.vec.Vec U8) (k : Usize) (hk : k.val ≤ 48)
    (pre : List U8) (hol : pre.length + 48 ≤ Usize.max) (hout : out.val = pre ++ cx.val.take k.val) :
    root.commit_points_loop4 cx out k ⦃ r => r.val = pre ++ cx.val ⦄ := by
  unfold root.commit_points_loop4
  have hcl : cx.val.length = 48 := by simp
  split
  · have hk48 : k.val < 48 := by scalar_tac
    step as ⟨b, hb⟩
    have hpl : out.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; rw [hout]; simp; omega
    step with alloc.vec.Vec.push_spec out b hpl as ⟨out1, hout1⟩
    step as ⟨k1, hk1⟩
    apply cp_loop4_spec cx out1 k1 (by scalar_tac) pre hol
    rw [hout1, hout, hk1, List.take_add_one, List.getElem?_eq_getElem (by omega), hb]; simp
  · simp only [WP.spec_ok]
    have : k.val = 48 := by scalar_tac
    rw [hout, this, List.take_of_length_le (by omega)]
termination_by 48 - k.val
decreasing_by scalar_decr_tac

theorem col_get (P : Array JamCrypto.Ring.Curve.Aff) (f : JamCrypto.Ring.Curve.Aff → Nat) (dom i : Nat)
    (hi : i < P.size) : (P.map f ++ Array.replicate (dom - P.size) 0)[i]! = f P[i]! := by
  rw [getElem!_pos _ i (by simp; omega), Array.getElem_append_left (by simp; omega), getElem!_pos P i hi]
  simp

theorem col_zero (P : Array JamCrypto.Ring.Curve.Aff) (f : JamCrypto.Ring.Curve.Aff → Nat) (dom i : Nat)
    (h1 : P.size ≤ i) (h2 : i < dom) : (P.map f ++ Array.replicate (dom - P.size) 0)[i]! = 0 := by
  rw [getElem!_pos _ i (by simp; omega), Array.getElem_append_right (by simp; omega)]
  simp

theorem cp_loop0_spec (pts : alloc.vec.Vec curve.Aff) (P : Array JamCrypto.Ring.Curve.Aff) (hP : VRel CAff pts.val P)
    (dom : Nat) (hd : P.size ≤ dom) (hdm : dom ≤ Usize.max)
    (xs ys : alloc.vec.Vec fr.Fr) (i : Usize) (hi : i.val ≤ P.size)
    (hxs : VPre FrRepr xs.val (P.map (·.x) ++ Array.replicate (dom - P.size) 0)) (hxl : xs.val.length = i.val)
    (hys : VPre FrRepr ys.val (P.map (·.y) ++ Array.replicate (dom - P.size) 0)) (hyl : ys.val.length = i.val) :
    root.commit_points_loop0 pts xs ys i ⦃ r =>
      VPre FrRepr r.1.val (P.map (·.x) ++ Array.replicate (dom - P.size) 0) ∧ r.1.val.length = P.size ∧
      VPre FrRepr r.2.val (P.map (·.y) ++ Array.replicate (dom - P.size) 0) ∧ r.2.val.length = P.size ⦄ := by
  unfold root.commit_points_loop0
  have hpl : pts.val.length = P.size := hP.1
  simp only []
  split
  · have hip : i.val < P.size := by scalar_tac
    step as ⟨a, ha⟩
    have hpa := hP.2 i.val (by omega)
    rw [← ha] at hpa
    have hxl' : xs.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
    step with alloc.vec.Vec.push_spec xs a.x hxl' as ⟨xs1, hxs1⟩
    have hyl' : ys.length < Usize.max := by simp only [alloc.vec.Vec.length]; omega
    step with alloc.vec.Vec.push_spec ys a.y hyl' as ⟨ys1, hys1⟩
    step as ⟨i2, hi2⟩
    apply cp_loop0_spec pts P hP dom hd hdm xs1 ys1 i2 (by scalar_tac)
    · rw [hxs1]; refine vpre_push hxs (by simp; omega) ?_
      rw [hxl, col_get P _ dom i.val hip]; exact hpa.1
    · rw [hxs1]; simp [hxl, hi2]
    · rw [hys1]; refine vpre_push hys (by simp; omega) ?_
      rw [hyl, col_get P _ dom i.val hip]; exact hpa.2
    · rw [hys1]; simp [hyl, hi2]
  · simp only [WP.spec_ok]
    have : i.val = P.size := by scalar_tac
    exact ⟨hxs, by omega, hys, by omega⟩
termination_by P.size - i.val
decreasing_by scalar_decr_tac

theorem cp_loop1_spec (P : Array JamCrypto.Ring.Curve.Aff) (dom : Usize) (hd : P.size ≤ dom.val)
    (xs ys : alloc.vec.Vec fr.Fr) (j : Usize) (hj : j.val ≤ dom.val) (hj0 : P.size ≤ j.val)
    (hxs : VPre FrRepr xs.val (P.map (·.x) ++ Array.replicate (dom.val - P.size) 0)) (hxl : xs.val.length = j.val)
    (hys : VPre FrRepr ys.val (P.map (·.y) ++ Array.replicate (dom.val - P.size) 0)) (hyl : ys.val.length = j.val) :
    root.commit_points_loop1 dom xs ys j ⦃ r =>
      FrVec r.1.val (P.map (·.x) ++ Array.replicate (dom.val - P.size) 0) ∧
      FrVec r.2.val (P.map (·.y) ++ Array.replicate (dom.val - P.size) 0) ⦄ := by
  unfold root.commit_points_loop1
  split
  · have hjd : j.val < dom.val := by scalar_tac
    step with fr_zero_spec as ⟨f, hf⟩
    have hxl' : xs.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec xs f hxl' as ⟨xs1, hxs1⟩
    have hyl' : ys.length < Usize.max := by simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec ys f hyl' as ⟨ys1, hys1⟩
    step as ⟨j1, hj1⟩
    apply cp_loop1_spec P dom hd xs1 ys1 j1 (by scalar_tac) (by scalar_tac)
    · rw [hxs1]; refine vpre_push hxs (by simp; omega) ?_
      rw [hxl, col_zero P _ dom.val j.val hj0 hjd]; exact hf
    · rw [hxs1]; simp [hxl, hj1]
    · rw [hys1]; refine vpre_push hys (by simp; omega) ?_
      rw [hyl, col_zero P _ dom.val j.val hj0 hjd]; exact hf
    · rw [hys1]; simp [hyl, hj1]
  · simp only [WP.spec_ok]
    have : j.val = dom.val := by scalar_tac
    exact ⟨vpre_full hxs (by simp; omega), vpre_full hys (by simp; omega)⟩
termination_by dom.val - j.val
decreasing_by scalar_decr_tac

theorem pc_size (dom : Nat) (KL : List JamCrypto.Ring.Curve.Aff) (k : JamCrypto.Ring.Consts) :
    (JamCrypto.Ring.pointsColumn dom KL k).size = JamCrypto.Ring.keysetSize dom + 253 := by
  rw [pointsColumn_eq, pcol_size, bm_size]

/-- The ring commitment of the keys (no selector cache): jam-lean's `Ring.commitPoints`. -/
theorem commit_points_spec (S : srs.Srs) (s : JamCrypto.Ring.Srs) (hS : SrsRepr S s) (dom : Usize)
    (hd : 257 ≤ dom.val) (hd2 : dom.val ≤ 2 ^ 16) (keys : Slice (Std.Array U8 32#usize)) (pad h : curve.Aff)
    (k : JamCrypto.Ring.Consts) (hpad : CAff pad k.padding) (hh : CAff h k.blinding) :
    root.commit_points S dom keys pad h ⦃ out =>
      sbytes (alloc.vec.Vec.deref out) = JamCrypto.Ring.commitPoints s dom.val (keyPts keys.val k) k ⦄ := by
  unfold root.commit_points
  rw [commitPoints_nil s hS.2.2]
  have hm := umax
  step with points_column_spec dom hd (by omega) keys pad h k hpad hh as ⟨pts, hpts⟩
  generalize hP : JamCrypto.Ring.pointsColumn dom.val (keyPts keys.val k) k = P at hpts ⊢
  have hPs : P.size = dom.val - 4 := by rw [← hP, pc_size, keysetSize_eq]; omega
  step with cp_loop0_spec pts P hpts dom.val (by omega) (by omega) (alloc.vec.Vec.new fr.Fr) (alloc.vec.Vec.new fr.Fr)
    0#usize (by simp) ⟨by simp, fun i h => absurd h (by simp)⟩ (by simp) ⟨by simp, fun i h => absurd h (by simp)⟩
    (by simp) as ⟨xs, ys, hxs, hxl, hys, hyl⟩
  step with cp_loop1_spec P dom (by omega) xs ys (alloc.vec.Vec.len pts) (by simp [hpts.1]; omega)
    (by simp [hpts.1]) hxs (by simp [hxl, hpts.1]) hys (by simp [hyl, hpts.1]) as ⟨xs1, ys1, hxs1, hys1⟩
  have hXs : (P.map (fun p : JamCrypto.Ring.Curve.Aff => p.x) ++ Array.replicate (dom.val - P.size) 0).size = dom.val := by simp; omega
  have hYs : (P.map (fun p : JamCrypto.Ring.Curve.Aff => p.y) ++ Array.replicate (dom.val - P.size) 0).size = dom.val := by simp; omega
  step with commit_column_spec S s hS (alloc.vec.Vec.deref xs1) _ (by rw [deref_val]; exact hxs1)
    (by simp only [Slice.length, deref_val]; rw [hxs1.1, hXs]; omega)
    (by simp only [Slice.length, deref_val]; rw [hxs1.1, hXs]; omega)
    (by simp only [Slice.length, deref_val]; rw [hxs1.1, hXs]; omega) as ⟨cx, hcx⟩
  step with commit_column_spec S s hS (alloc.vec.Vec.deref ys1) _ (by rw [deref_val]; exact hys1)
    (by simp only [Slice.length, deref_val]; rw [hys1.1, hYs]; omega)
    (by simp only [Slice.length, deref_val]; rw [hys1.1, hYs]; omega)
    (by simp only [Slice.length, deref_val]; rw [hys1.1, hYs]; omega) as ⟨cy, hcy⟩
  step with selector_column_spec dom hd as ⟨v, hv⟩
  have hSs : (JamCrypto.Ring.selectorColumn dom.val).size = dom.val := by
    rw [selectorColumn_eq, keysetSize_eq]; simp; omega
  step with commit_column_spec S s hS (alloc.vec.Vec.deref v) _ (by rw [deref_val]; exact hv)
    (by simp only [Slice.length, deref_val]; rw [hv.1, hSs]; omega)
    (by simp only [Slice.length, deref_val]; rw [hv.1, hSs]; omega)
    (by simp only [Slice.length, deref_val]; rw [hv.1, hSs]; omega) as ⟨cs, hcs⟩
  step with cp_loop2_spec cx (alloc.vec.Vec.new U8) 0#usize (by simp) [] (by simp; omega) (by simp) as ⟨o1, ho1⟩
  step with cp_loop3_spec cy o1 0#usize (by simp) cx.val (by simp; omega) (by simp [ho1]) as ⟨o2, ho2⟩
  step with cp_loop4_spec cs o2 0#usize (by simp) (cx.val ++ cy.val) (by simp; omega) (by simp [ho2]) as ⟨o3, ho3⟩
  rw [← hcx, ← hcy, ← hcs, sbytes, deref_val, ho3]
  simp [abytes]

theorem root_with_spec (S : srs.Srs) (s : JamCrypto.Ring.Srs) (hS : SrsRepr S s) (ringSize : Usize)
    (hr : 257 ≤ JamCrypto.Ring.domainSize ringSize.val) (hr2 : JamCrypto.Ring.domainSize ringSize.val ≤ 2 ^ 16)
    (hrs : ringSize.val + 257 ≤ 2 ^ 30)
    (keys : Slice (Std.Array U8 32#usize)) (pad h : curve.Aff)
    (k : JamCrypto.Ring.Consts) (hpad : CAff pad k.padding) (hh : CAff h k.blinding) :
    root.root_with S ringSize keys pad h ⦃ out =>
      sbytes (alloc.vec.Vec.deref out) = JamCrypto.Ring.root s ringSize.val (keys.val.map abytes) k ⦄ := by
  unfold root.root_with
  rw [root_eq]
  step with domain_size_spec ringSize hrs as ⟨dom, hdom⟩
  have hgl : S.g1.val.length = s.g1.size := by rw [hS.1.length_eq, Array.length_toList]
  rw [← hdom]
  by_cases hlt : s.g1.size < dom.val
  · have : alloc.vec.Vec.len S.g1 < dom := by simp [hgl]; exact hlt
    simp only [this, hlt, ↓reduceIte, WP.spec_ok]; simp [sbytes, deref_val]
  · have : ¬ alloc.vec.Vec.len S.g1 < dom := by simp [hgl]; omega
    simp only [this, hlt, ↓reduceIte]
    have := commit_points_spec S s hS dom (by omega) (by omega) keys pad h k hpad hh
    simpa [keyPts] using this

theorem keyset_2048 : JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081 = 1791 := by
  rw [keysetSize_eq, domain081_eq]

theorem domain_1791 : JamCrypto.Ring.domainSize 1791 = 2048 := by
  rw [domainSize_eq, nextPow2_eq]; decide

/-- **The ring root** $\mathcal{O}$ (GP v0.8.1, `Reading.vectors`, domain 2048): for an SRS `S`
    representing jam-lean's `s` and any 32-octet keys, `root::root S keys` returns the octets of
    jam-lean's `Ring.root s (keysetSize domain081) keys (Consts.v081 .vectors)`, the closed model's
    `bsRingRoot`. -/
theorem ring_root_spec (S : srs.Srs) (s : JamCrypto.Ring.Srs) (hS : SrsRepr S s)
    (keys : Slice (Std.Array U8 32#usize)) :
    root.root S keys ⦃ out => sbytes (alloc.vec.Vec.deref out) =
      JamCrypto.Ring.root s (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081) (keys.val.map abytes)
        (JamCrypto.Ring.Consts.v081 .vectors) ⦄ := by
  unfold root.root
  have hd : root.DOMAIN_081.val = 2048 := by unfold root.DOMAIN_081; rfl
  step with keyset_size_spec root.DOMAIN_081 (by rw [hd]; norm_num) as ⟨i, hi⟩
  rw [hd] at hi
  step with padding_spec as ⟨a, ha⟩
  step with blinding_base_spec as ⟨a1, ha1⟩
  rw [keyset_2048]
  have hi' : i.val = 1791 := by rw [hi, ← domain081_eq, keyset_2048]
  have := root_with_spec S s hS i (by rw [hi', domain_1791]; norm_num) (by rw [hi', domain_1791]; norm_num)
    (by rw [hi']; norm_num) keys a a1 (JamCrypto.Ring.Consts.v081 .vectors)
    (by rw [v081Vectors_eq]; exact ha) (by rw [v081Vectors_eq]; exact ha1)
  rw [hi'] at this
  exact this

/-- The SRS hypothesis is satisfiable: the empty SRS represents jam-lean's empty SRS (and the root
    of any keys is then empty, as jam-lean's). -/
theorem srsRepr_empty : SrsRepr ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ ⟨#[], #[], []⟩ :=
  ⟨by simp, by simp, rfl⟩

theorem ring_root_empty (keys : Slice (Std.Array U8 32#usize)) :
    root.root ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ keys ⦃ out =>
      sbytes (alloc.vec.Vec.deref out) = JamCrypto.Ring.root ⟨#[], #[], []⟩
        (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081) (keys.val.map abytes) (JamCrypto.Ring.Consts.v081 .vectors) ⦄ :=
  ring_root_spec _ _ srsRepr_empty keys

/-- With the selector cache precomputed by `Ring.withSelectors` (as jam-lean's closed model may load
    it), the root is the same. -/
theorem ring_root_withSelectors_spec (S : srs.Srs) (s : JamCrypto.Ring.Srs) (hS : SrsRepr S s) (sizes : List Nat)
    (keys : Slice (Std.Array U8 32#usize)) :
    root.root S keys ⦃ out => sbytes (alloc.vec.Vec.deref out) =
      JamCrypto.Ring.root (JamCrypto.Ring.withSelectors s sizes) (JamCrypto.Ring.keysetSize JamCrypto.Ring.domain081)
        (keys.val.map abytes) (JamCrypto.Ring.Consts.v081 .vectors) ⦄ := by
  rw [root_withSelectors s hS.2.2]
  exact ring_root_spec S s hS keys

end Refines.JamRing
