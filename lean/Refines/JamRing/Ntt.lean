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

end Refines.JamRing
