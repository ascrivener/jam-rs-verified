import Refines.JamRing.Curve

/-! # The NTT and interpolation (`crates/jam-ring/src/ntt.rs`) against jam-lean's

`ntt_spec`: jam-lean's `Ring.ntt` (bit-reversal permutation, then the radix-2 stages), for vectors
of at most $2^{32}$ entries. `interpolate_spec`: jam-lean's `Ring.interpolate`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRing

open jam_ring jam_crypto_field Refines.JamCryptoField Spec.Ring Bridge

theorem umax : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem log2_loop_spec (r v : Usize) (hr : r.val + Nat.log2 v.val ≤ Usize.max) :
    ntt.log2_loop r v ⦃ x => x.val = r.val + Nat.log2 v.val ⦄ := by
  unfold ntt.log2_loop
  split
  · have hv : 2 ≤ v.val := by scalar_tac
    have hl : Nat.log2 v.val = Nat.log2 (v.val / 2) + 1 := by
      rw [Nat.log2_def]; simp [show ¬ v.val < 2 by omega]
    step as ⟨v1, hv1⟩
    step as ⟨r1, hr1⟩
    have := log2_loop_spec r1 v1 (by rw [hr1, hv1]; omega)
    rw [hr1, hv1] at this
    rw [hl]; simpa [Nat.add_assoc, Nat.add_comm 1] using this
  · simp only [WP.spec_ok]
    have : v.val < 2 := by scalar_tac
    rw [Nat.log2_def]; simp [this]
termination_by v.val
decreasing_by scalar_decr_tac

theorem log2_spec (n : Usize) : ntt.log2 n ⦃ x => x.val = Nat.log2 n.val ⦄ := by
  unfold ntt.log2
  have hl : Nat.log2 n.val ≤ n.val := Nat.log2_le_self _
  have := log2_loop_spec 0#usize n (by simp; scalar_tac)
  simpa using this

theorem bitrev_loop_spec (bits r v k : Usize) (hk : k.val ≤ bits.val) (hb : bits.val ≤ 32)
    (hr : r.val < 2 ^ k.val) :
    ntt.bitrev_loop bits r v k ⦃ x =>
      x.val = ((fun s : Nat × Nat => (2 * s.1 + s.2 % 2, s.2 / 2))^[bits.val - k.val] (r.val, v.val)).1 ⦄ := by
  unfold ntt.bitrev_loop
  split
  · have hkb : k.val < bits.val := by scalar_tac
    have hit : bits.val - k.val = (bits.val - (k.val + 1)) + 1 := by omega
    have hp : (2 : Nat) ^ k.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : (2 : Nat) ^ 32 - 1 ≤ Usize.max := umax
    have hr2 : 2 * r.val + 1 ≤ 2 ^ 32 - 1 := by omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨r1, hr1⟩
    step as ⟨v1, hv1⟩
    step as ⟨k1, hk1⟩
    have hr1' : r1.val < 2 ^ k1.val := by
      rw [hr1, hi, hi1, hk1, pow_succ]; have := Nat.mod_lt v.val (show 2 > 0 by norm_num); omega
    have := bitrev_loop_spec bits r1 v1 k1 (by scalar_tac) hb hr1'
    rw [hk1, hr1, hi, hi1, hv1] at this
    rw [hit, Function.iterate_succ_apply]; exact this
  · simp only [WP.spec_ok]
    have : bits.val - k.val = 0 := by scalar_tac
    rw [this]; rfl
termination_by bits.val - k.val
decreasing_by scalar_decr_tac

theorem bitrev_spec (bits i : Usize) (hb : bits.val ≤ 32) :
    ntt.bitrev bits i ⦃ x => x.val = JamCrypto.Ring.bitrev bits.val i.val ⦄ := by
  unfold ntt.bitrev
  rw [bitrev_eq]
  have := bitrev_loop_spec bits 0#usize i 0#usize (by simp) hb (by simp)
  simpa using this

theorem pow_u64_spec {a : fr.Fr} {x : Nat} (ha : FrRepr a x) (e : U64) :
    ntt.pow_u64 a e ⦃ c => FrRepr c (JamCrypto.Fr.pow x e.val) ⦄ := by
  unfold ntt.pow_u64
  step with rpow ha (Std.Array.make 4#usize [e, 0#u64, 0#u64, 0#u64]) as ⟨c, hc⟩
  simpa [limbsVal, Std.Array.make] using hc

theorem of_usize_spec (n : Usize) : ntt.of_usize n ⦃ c => FrRepr c n.val ⦄ := by
  unfold ntt.of_usize
  step as ⟨i, hi⟩
  step with fr_from_u64_spec i as ⟨c, hc⟩
  have : i.val = n.val := by
    rw [hi, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have := n.hBounds; rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits] <;> omega
  rw [this] at hc; exact hc

theorem copy_loop_spec (a : Slice fr.Fr) (A : Array Nat) (hA : FrVec a.val A) (n : Usize) (hn : n.val = a.length)
    (v : alloc.vec.Vec fr.Fr) (i : Usize) (hi : i.val ≤ n.val)
    (hv : FrVec v.val (A.extract 0 i.val)) :
    ntt.ntt_loop0 a n v i ⦃ r => FrVec r.val A ⦄ := by
  unfold ntt.ntt_loop0
  split
  · have hil : i.val < a.length := by scalar_tac
    step as ⟨f, hf⟩
    have hvl : v.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; have := hv.1; simp at this; scalar_tac
    step with alloc.vec.Vec.push_spec v f hvl as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    apply copy_loop_spec a A hA n hn v1 i1 (by scalar_tac)
    rw [hv1, hi1]
    have hAs : A.size = a.length := hA.1.symm
    have : A.extract 0 (i.val + 1) = (A.extract 0 i.val).push A[i.val]! := by
      apply Array.ext'
      simp [Array.toList_extract, List.extract, List.take_add_one, getElem!_def,
        show i.val < A.size by omega]
    rw [this]
    exact frVec_push hv (by rw [hf]; exact frVec_get hA i.val hil)
  · simp only [WP.spec_ok]
    have : i.val = A.size := by have := hA.1; scalar_tac
    rw [this, Array.extract_size] at hv; exact hv
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem frVec_swap {l : List fr.Fr} {A : Array Nat} (h : FrVec l A) (i j : Nat) (hi : i < l.length)
    (hj : j < l.length) : FrVec ((l.set i l[j]).set j l[i]) (A.swapIfInBounds i j) := by
  have hiA : i < A.size := by rw [← h.1]; exact hi
  have hjA : j < A.size := by rw [← h.1]; exact hj
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  simp only [List.length_set] at hk
  have hkA : k < A.size := by rw [← h.1]; exact hk
  rw [getElem!_pos (A.swapIfInBounds i j) k (by simpa using hkA)]
  by_cases hkj : k = j
  · subst hkj
    simp only [List.getElem_set_self, _root_.Array.getElem_swapIfInBounds_right hiA]
    have := h.2 i hi; rw [getElem!_pos A i hiA] at this; exact this
  · rw [List.getElem_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki
      simp only [List.getElem_set_self, _root_.Array.getElem_swapIfInBounds_left hjA]
      have := h.2 j hj; rw [getElem!_pos A j hjA] at this; exact this
    · rw [List.getElem_set_ne (Ne.symm hki), _root_.Array.getElem_swapIfInBounds_of_ne_of_ne hki hkj]
      have := h.2 k hk; rw [getElem!_pos A k hkA] at this; exact this

theorem swapIf_out (A : Array Nat) (i j : Nat) (hj : ¬ j < A.size) : A.swapIfInBounds i j = A := by
  simp [Array.swapIfInBounds, hj]

theorem permStep_size (bits : Nat) (L : List Nat) (A0 : Array Nat) :
    (L.foldl (permStep bits) A0).size = A0.size := by
  induction L generalizing A0 with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih]; unfold permStep; split <;> simp

theorem perm_loop_spec (n bits : Usize) (hb : bits.val ≤ 32) (v : alloc.vec.Vec fr.Fr) (A0 : Array Nat)
    (hn : n.val = A0.size) (i : Usize) (hi : i.val ≤ n.val)
    (hv : FrVec v.val ((List.range' 0 i.val).foldl (permStep bits.val) A0)) :
    ntt.ntt_loop1 n bits v i ⦃ r => FrVec r.val ((List.range' 0 n.val).foldl (permStep bits.val) A0) ⦄ := by
  unfold ntt.ntt_loop1
  have hsz : ∀ m, ((List.range' 0 m).foldl (permStep bits.val) A0).size = A0.size :=
    fun m => permStep_size _ _ _
  split
  · have hin : i.val < n.val := by scalar_tac
    have hr : List.range' 0 (i.val + 1) = List.range' 0 i.val ++ [i.val] := by
      rw [List.range'_1_concat]; simp
    have hst : (List.range' 0 (i.val + 1)).foldl (permStep bits.val) A0 =
        permStep bits.val ((List.range' 0 i.val).foldl (permStep bits.val) A0) i.val := by
      rw [hr, List.foldl_append]; rfl
    have hAs := hsz i.val
    generalize (List.range' 0 i.val).foldl (permStep bits.val) A0 = A at hv hst hAs
    have hvl : v.val.length = n.val := by rw [hv.1, hAs, hn]
    step with bitrev_spec bits i hb as ⟨j, hj⟩
    rw [show permStep bits.val A i.val = (if i.val < JamCrypto.Ring.bitrev bits.val i.val then
      A.swapIfInBounds i.val (JamCrypto.Ring.bitrev bits.val i.val) else A) from rfl, ← hj] at hst
    by_cases hij : i.val < j.val
    · have hij' : i < j := hij
      simp only [hij, ↓reduceIte] at hst
      simp only [hij', ↓reduceIte]
      by_cases hjn : j.val < n.val
      · have hjn' : j < n := hjn
        simp only [hjn', ↓reduceIte]
        step as ⟨tmp, htmp⟩
        step as ⟨f, hf⟩
        step as ⟨x, h1, h2⟩
        obtain ⟨x1, back⟩ := x
        simp only at h2
        simp only [h2]
        step as ⟨y, h3, h4⟩
        obtain ⟨y1, back1⟩ := y
        simp only at h4
        simp only [h4]
        step as ⟨i1, hi1⟩
        apply perm_loop_spec n bits hb ((v.set i f).set j tmp) A0 hn i1 (by scalar_tac)
        rw [hi1, hst]
        simp only [alloc.vec.Vec.set_val_eq]
        rw [htmp, hf]
        exact frVec_swap hv i.val j.val (by rw [hvl]; exact hin) (by rw [hvl]; exact hjn)
      · have hjn' : ¬ j < n := hjn
        simp only [hjn', ↓reduceIte, Std.bind_ok]
        step as ⟨i1, hi1⟩
        apply perm_loop_spec n bits hb v A0 hn i1 (by scalar_tac)
        rw [hi1, hst, swapIf_out A i.val j.val (by rw [hAs, ← hn]; exact hjn)]; exact hv
    · have hij' : ¬ i < j := hij
      simp only [hij, ↓reduceIte] at hst
      simp only [hij', ↓reduceIte, Std.bind_ok]
      step as ⟨i1, hi1⟩
      apply perm_loop_spec n bits hb v A0 hn i1 (by scalar_tac)
      rw [hi1, hst]; exact hv
  · simp only [WP.spec_ok]
    have : i.val = n.val := by scalar_tac
    rw [this] at hv; exact hv
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The twiddle iteration with $w_l$ given. -/
def twIt (wl : Nat) (s : Array Nat × Nat) : Array Nat × Nat := (s.1.push s.2, JamCrypto.Fr.mul s.2 wl)

theorem twiddles_eq (w n len : Nat) : twiddles w n len = ((twIt (JamCrypto.Fr.pow w (n / len)))^[len / 2] (#[], 1)).1 := rfl

theorem twIt_size (wl q : Nat) : ((twIt wl)^[q] (#[], 1)).1.size = q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply']; simp [twIt, ih]

theorem tw_loop_spec (wl : fr.Fr) (WL : Nat) (hwl : FrRepr wl WL) (half : Usize) (tw : alloc.vec.Vec fr.Fr)
    (t : fr.Fr) (q : Usize) (hq : q.val ≤ half.val)
    (htw : FrVec tw.val ((twIt WL)^[q.val] (#[], 1)).1) (ht : FrRepr t ((twIt WL)^[q.val] (#[], 1)).2) :
    ntt.ntt_loop2_loop0 wl half tw t q ⦃ r => FrVec r.val ((twIt WL)^[half.val] (#[], 1)).1 ⦄ := by
  unfold ntt.ntt_loop2_loop0
  split
  · have htl : tw.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; rw [htw.1, twIt_size]; scalar_tac
    step with alloc.vec.Vec.push_spec tw t htl as ⟨tw1, htw1⟩
    step with rmul ht hwl as ⟨t1, ht1⟩
    step as ⟨q1, hq1⟩
    apply tw_loop_spec wl WL hwl half tw1 t1 q1 (by scalar_tac)
    · rw [hq1, Function.iterate_succ_apply', htw1]; exact frVec_push htw ht
    · rw [hq1, Function.iterate_succ_apply']; exact ht1
  · simp only [WP.spec_ok]
    have : q.val = half.val := by scalar_tac
    rw [this] at htw; exact htw
termination_by half.val - q.val
decreasing_by scalar_decr_tac

theorem bfly_size (tw : Array Nat) (len s : Nat) (L : List Nat) (V : Array Nat) :
    (L.foldl (bfly tw len s) V).size = V.size := by
  induction L generalizing V with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih]; simp [bfly]

theorem bfly_loop_spec (v : alloc.vec.Vec fr.Fr) (V : Array Nat) (half : Usize) (tw : alloc.vec.Vec fr.Fr)
    (TW : Array Nat) (htw : FrVec tw.val TW) (htws : TW.size = half.val) (base : Usize) (len s : Nat)
    (hlen : len / 2 = half.val) (hbase : base.val = s * len) (hfit : base.val + 2 * half.val ≤ V.size)
    (k : Usize) (hk : k.val ≤ half.val)
    (hv : FrVec v.val ((List.range' 0 k.val).foldl (bfly TW len s) V)) :
    ntt.ntt_loop2_loop1_loop0 v half tw base k ⦃ r => FrVec r.val ((List.range' 0 half.val).foldl (bfly TW len s) V) ⦄ := by
  unfold ntt.ntt_loop2_loop1_loop0
  split
  · have hkh : k.val < half.val := by scalar_tac
    have hr : List.range' 0 (k.val + 1) = List.range' 0 k.val ++ [k.val] := by
      rw [List.range'_1_concat]; simp
    have hst : (List.range' 0 (k.val + 1)).foldl (bfly TW len s) V =
        bfly TW len s ((List.range' 0 k.val).foldl (bfly TW len s) V) k.val := by
      rw [hr, List.foldl_append]; rfl
    have hVs := bfly_size TW len s (List.range' 0 k.val) V
    generalize (List.range' 0 k.val).foldl (bfly TW len s) V = W at hv hst hVs
    have hvl : v.val.length = V.size := by rw [hv.1, hVs]
    step as ⟨i, hi⟩
    have hb0 : i.val + half.val < v.val.length := by rw [hvl, hi]; omega
    step as ⟨u, hu⟩
    have hu' : FrRepr u W[i.val]! := by rw [hu]; exact frVec_get hv i.val (by omega)
    step as ⟨i1, hi1⟩
    have hb1 : i1.val < v.val.length := by rw [hi1]; omega
    step as ⟨f, hf⟩
    have hf' : FrRepr f W[i1.val]! := by rw [hf]; exact frVec_get hv i1.val hb1
    have hkt : k.val < tw.val.length := by rw [htw.1, htws]; exact hkh
    step as ⟨f1, hf1⟩
    have hf1' : FrRepr f1 TW[k.val]! := by rw [hf1]; exact frVec_get htw k.val hkt
    step with rmul hf' hf1' as ⟨x, hx⟩
    step with radd hu' hx as ⟨f2, hf2⟩
    step as ⟨y1, back, h1, h2⟩
    step with rsub hu' hx as ⟨f3, hf3⟩
    step as ⟨i2, hi2⟩
    have hb2 : i2.val < (back f2).length := by
      rw [h2]; simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set]; omega
    step as ⟨z1, back1, h3, h4⟩
    step as ⟨k1, hk1⟩
    apply bfly_loop_spec _ V half tw TW htw htws base len s hlen hbase hfit k1 (by scalar_tac)
    rw [hk1, hst, h4, h2]
    simp only [alloc.vec.Vec.set_val_eq]
    have hiv : i.val = s * len + k.val := by rw [hi, hbase]
    have hi1v : i1.val = i.val + len / 2 := by rw [hi1, hlen]
    have e : i2.val = i1.val := by rw [hi2, hi1]
    unfold bfly
    rw [e, ← hiv, ← hi1v]
    exact frVec_set (frVec_set hv i.val (by omega) hf2) i1.val (by simp; omega) hf3
  · simp only [WP.spec_ok]
    have : k.val = half.val := by scalar_tac
    rw [this] at hv; exact hv
termination_by half.val - k.val
decreasing_by scalar_decr_tac

theorem block_size (tw : Array Nat) (len : Nat) (L : List Nat) (V : Array Nat) :
    (L.foldl (block tw len) V).size = V.size := by
  induction L generalizing V with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih]; unfold block; rw [bfly_size]

theorem block_loop_spec (n : Usize) (v : alloc.vec.Vec fr.Fr) (V : Array Nat) (hVs : V.size = n.val)
    (len half : Usize) (hlen : 2 ≤ len.val) (hhalf : half.val = len.val / 2)
    (tw : alloc.vec.Vec fr.Fr) (TW : Array Nat) (htw : FrVec tw.val TW) (htws : TW.size = half.val)
    (s : Usize) (hs : s.val ≤ n.val / len.val)
    (hv : FrVec v.val ((List.range' 0 s.val).foldl (block TW len.val) V)) :
    ntt.ntt_loop2_loop1 n v len half tw s ⦃ r =>
      FrVec r.val ((List.range' 0 (n.val / len.val)).foldl (block TW len.val) V) ⦄ := by
  unfold ntt.ntt_loop2_loop1
  have hl0 : len.val ≠ 0 := by omega
  step as ⟨i, hi⟩
  split
  · have hsl : s.val < n.val / len.val := by scalar_tac
    have hfit : s.val * len.val + len.val ≤ n.val := by
      have := Nat.div_mul_le_self n.val len.val
      have : (s.val + 1) * len.val ≤ n.val / len.val * len.val := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hr : List.range' 0 (s.val + 1) = List.range' 0 s.val ++ [s.val] := by
      rw [List.range'_1_concat]; simp
    have hst : (List.range' 0 (s.val + 1)).foldl (block TW len.val) V =
        block TW len.val ((List.range' 0 s.val).foldl (block TW len.val) V) s.val := by
      rw [hr, List.foldl_append]; rfl
    have hWs := block_size TW len.val (List.range' 0 s.val) V
    generalize (List.range' 0 s.val).foldl (block TW len.val) V = W at hv hst hWs
    step as ⟨base, hbase⟩
    step with bfly_loop_spec v W half tw TW htw htws base len.val s.val (by rw [hhalf]) hbase
      (by rw [hWs, hVs, hbase, hhalf]; omega) 0#usize (by simp) (by simpa using hv) as ⟨v1, hv1⟩
    step as ⟨s1, hs1⟩
    apply block_loop_spec n v1 V hVs len half hlen hhalf tw TW htw htws s1 (by scalar_tac)
    rw [hs1, hst]; unfold block; rw [← hhalf]; exact hv1
  · simp only [WP.spec_ok]
    have : s.val = n.val / len.val := by scalar_tac
    rw [this] at hv; exact hv
termination_by n.val / len.val - s.val
decreasing_by scalar_decr_tac

theorem stage_iter (w n k : Nat) (st : Array Nat × Nat) :
    ((stage w n)^[k] st).2 = 2 ^ k * st.2 ∧ ((stage w n)^[k] st).1.size = st.1.size := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2⟩ := ih (stage w n st)
    refine ⟨?_, ?_⟩
    · rw [h1]; simp [stage, pow_succ]; ring
    · rw [h2]; simp [stage, block_size]

theorem stage_loop_spec (w : fr.Fr) (W : Nat) (hw : FrRepr w W) (n bits : Usize) (hbits : bits.val ≤ 29)
    (P : Array Nat) (hPs : P.size = n.val) (v : alloc.vec.Vec fr.Fr) (len stg : Usize) (hstg : stg.val ≤ bits.val)
    (hlen : len.val = ((stage W n.val)^[stg.val] (P, 2)).2)
    (hv : FrVec v.val ((stage W n.val)^[stg.val] (P, 2)).1) :
    ntt.ntt_loop2 w n bits v len stg ⦃ r => FrVec r.val ((stage W n.val)^[bits.val] (P, 2)).1 ⦄ := by
  unfold ntt.ntt_loop2
  have hl2 := (stage_iter W n.val stg.val (P, 2)).1
  have hls := (stage_iter W n.val stg.val (P, 2)).2
  simp only at hl2 hls
  split
  · have hsb : stg.val < bits.val := by scalar_tac
    have hpow : (2 : Nat) ^ stg.val ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlenv : len.val = 2 ^ stg.val * 2 := by rw [hlen, hl2]
    have hm := umax
    have hp1 := Nat.one_le_two_pow (n := stg.val)
    have hl0 : len.val ≠ 0 := by omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = n.val / len.val := by
      rw [hi1, UScalar.cast_val_eq, hi]; apply Nat.mod_eq_of_lt
      have := Nat.div_le_self n.val len.val
      have := n.hBounds; rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits] <;> omega
    step with pow_u64_spec hw i1 as ⟨wl, hwl⟩
    rw [hi1v] at hwl
    step as ⟨half, hhalf⟩
    step with fr_one_spec as ⟨t, ht⟩
    step with tw_loop_spec wl _ hwl half (alloc.vec.Vec.new fr.Fr) t 0#usize (by simp) (by simpa using frVec_nil)
      (by simpa using ht) as ⟨tw, htw⟩
    have htws : ((twIt (JamCrypto.Fr.pow W (n.val / len.val)))^[half.val] (#[], 1)).1.size = half.val := twIt_size _ _
    step with block_loop_spec n v _ (by rw [hls, hPs]) len half (by omega) hhalf tw _ htw htws 0#usize (by simp)
      (by simpa using hv) as ⟨v1, hv1⟩
    step as ⟨len1, hlen1⟩
    step as ⟨stg1, hstg1⟩
    apply stage_loop_spec w W hw n bits hbits P hPs v1 len1 stg1 (by scalar_tac)
    · rw [hstg1, Function.iterate_succ_apply', hlen1, hlen]; simp [stage]; ring
    · rw [hstg1, Function.iterate_succ_apply']
      simp only [stage]
      rw [← hlen, twiddles_eq, ← hhalf]; exact hv1
  · simp only [WP.spec_ok]
    have : stg.val = bits.val := by scalar_tac
    rw [this] at hv; exact hv
termination_by bits.val - stg.val
decreasing_by scalar_decr_tac

/-- **The NTT**: jam-lean's `Ring.ntt`, for at most $2^{30} - 1$ entries. -/
theorem ntt_spec (a : Slice fr.Fr) (A : Array Nat) (hA : FrVec a.val A) (ha : a.length < 2 ^ 30)
    {w : fr.Fr} {W : Nat} (hw : FrRepr w W) :
    ntt.ntt a w ⦃ r => FrVec r.val (JamCrypto.Ring.ntt A W) ⦄ := by
  unfold ntt.ntt
  rw [ntt_eq]
  have hAs : A.size = a.length := hA.1.symm
  step with log2_spec (Slice.len a) as ⟨bits, hbits⟩
  have hb : bits.val ≤ 29 := by
    rw [hbits]
    rcases Nat.eq_zero_or_pos (Slice.len a).val with h | h
    · rw [h]; simp
    · have := (Nat.log2_lt (by omega)).mpr (show (Slice.len a).val < 2 ^ 30 by simpa using ha); omega
  step with copy_loop_spec a A hA (Slice.len a) (by simp) (alloc.vec.Vec.new fr.Fr) 0#usize (by simp)
    (by simpa using frVec_nil) as ⟨v, hv⟩
  step with perm_loop_spec (Slice.len a) bits (by omega) v A (by simp [hAs]) 0#usize (by simp) (by simpa using hv)
    as ⟨v1, hv1⟩
  have hn : (Slice.len a).val = A.size := by simp [hAs]
  have := stage_loop_spec w W hw (Slice.len a) bits hb ((List.range' 0 (Slice.len a).val).foldl (permStep bits.val) A)
    (by rw [permStep_size, hn]) v1 2#usize 0#usize (by simp)
    (by simp) (by simpa using hv1)
  rw [hbits] at this
  rw [hn] at this
  exact this

theorem omega_spec (dom : Usize) (hd : 0 < dom.val) :
    ntt.omega dom ⦃ c => FrRepr c (JamCrypto.Ring.omega dom.val) ⦄ := by
  unfold ntt.omega
  rw [omega_eq]
  step with fr_modulus_spec as ⟨md, hmd⟩
  step with sub_n_spec md (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) as ⟨rm1, bw, h1, h2⟩
  have hR : JamCrypto.Fr.R < 2 ^ 256 := by rw [R_val]; norm_num
  have hR1 : 1 ≤ JamCrypto.Fr.R := by rw [R_val]; norm_num
  have hone : limbsVal (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]).val = 1 := by
    simp [limbsVal, Std.Array.make]
  rw [hone, hmd] at h1
  have hbw : bw.val = 0 := by
    have := limbsVal_lt rm1.val; simp at this
    rcases Nat.eq_zero_or_pos bw.val with h | h
    · exact h
    · exfalso; have : 2 ^ 256 ≤ 2 ^ 256 * bw.val := Nat.le_mul_of_pos_right _ h; simp at h1; omega
  have hrm1 : limbsVal rm1.val = JamCrypto.Fr.R - 1 := by rw [hbw] at h1; simp at h1; omega
  step as ⟨i, hi⟩
  have hiv : i.val = dom.val := by
    rw [hi, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have := dom.hBounds; rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits] <;> omega
  have hdl : limbsVal (Std.Array.make 4#usize [i, 0#u64, 0#u64, 0#u64]).val = dom.val := by
    simp [limbsVal, Std.Array.make, hiv]
  have hdb : dom.val < 2 ^ 64 := by
    have := dom.hBounds; rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits] <;> omega
  step with divmod_n_spec rm1 (Std.Array.make 4#usize [i, 0#u64, 0#u64, 0#u64]) (by simp; scalar_tac)
    (by rw [hdl]; exact hd) (by rw [hdl]; simp; omega) as ⟨q, r, hq1, _hq2⟩
  rw [hrm1, hdl] at hq1
  step with generator_spec as ⟨g, hg⟩
  step with rpow hg q as ⟨c, hc⟩
  rw [hq1, generator_eq] at hc
  exact hc

theorem scale_loop_spec (n : Usize) (ninv : fr.Fr) (NI : Nat) (hni : FrRepr ninv NI) (c : alloc.vec.Vec fr.Fr)
    (C : Array Nat) (hC : FrVec c.val C) (hn : n.val = C.size) (out : alloc.vec.Vec fr.Fr) (i : Usize)
    (hi : i.val ≤ n.val) (hout : FrVec out.val ((C.extract 0 i.val).map (JamCrypto.Fr.mul · NI))) :
    ntt.interpolate_loop n ninv c out i ⦃ r => FrVec r.val (C.map (JamCrypto.Fr.mul · NI)) ⦄ := by
  unfold ntt.interpolate_loop
  split
  · have hil : i.val < C.size := by scalar_tac
    have hcl : i.val < c.val.length := by rw [hC.1]; exact hil
    step as ⟨f, hf⟩
    have hf' : FrRepr f C[i.val]! := by rw [hf]; exact frVec_get hC i.val hcl
    step with rmul hf' hni as ⟨f1, hf1⟩
    have hol : out.length < Usize.max := by
      simp only [alloc.vec.Vec.length]; have := hout.1; simp at this; scalar_tac
    step with alloc.vec.Vec.push_spec out f1 hol as ⟨out1, hout1⟩
    step as ⟨i1, hi1⟩
    apply scale_loop_spec n ninv NI hni c C hC hn out1 i1 (by scalar_tac)
    rw [hout1, hi1]
    have : (C.extract 0 (i.val + 1)).map (JamCrypto.Fr.mul · NI) =
        ((C.extract 0 i.val).map (JamCrypto.Fr.mul · NI)).push (JamCrypto.Fr.mul C[i.val]! NI) := by
      apply Array.ext'
      simp [Array.toList_extract, List.extract, List.take_add_one, hil]
    rw [this]; exact frVec_push hout hf1
  · simp only [WP.spec_ok]
    have : i.val = C.size := by scalar_tac
    rw [this, Array.extract_size] at hout; exact hout
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- **Interpolation**: jam-lean's `Ring.interpolate`, for at most $2^{30} - 1$ values. -/
theorem interpolate_spec (evals : Slice fr.Fr) (E : Array Nat) (hE : FrVec evals.val E) (hn : evals.length < 2 ^ 30)
    (hn0 : 0 < evals.length) :
    ntt.interpolate evals ⦃ r => FrVec r.val (JamCrypto.Ring.interpolate E) ⦄ := by
  unfold ntt.interpolate
  rw [interpolate_eq]
  have hEs : E.size = evals.length := hE.1.symm
  step with of_usize_spec (Slice.len evals) as ⟨f, hf⟩
  step with rinv hf as ⟨ninv, hninv⟩
  step with omega_spec (Slice.len evals) (by simpa using hn0) as ⟨om, hom⟩
  step with rinv hom as ⟨oi, hoi⟩
  step with ntt_spec evals E hE hn hoi as ⟨c, hc⟩
  have hl : (Slice.len evals).val = E.size := by simp [hEs]
  rw [hl] at hninv hc
  have hcs : (JamCrypto.Ring.ntt E (JamCrypto.Fr.inv (JamCrypto.Ring.omega E.size))).size = E.size := by
    rw [ntt_eq, (stage_iter _ _ _ _).2]; simp [permStep_size]
  exact scale_loop_spec (Slice.len evals) ninv _ hninv c _ hc (by rw [hcs, hl]) (alloc.vec.Vec.new fr.Fr) 0#usize
    (by simp) (by simpa using frVec_nil)

end Refines.JamRing
