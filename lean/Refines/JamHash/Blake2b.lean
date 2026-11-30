import Aeneas
import Generated.JamHash.Funs
import Spec.Blake2b
import Spec.ByteArray
import Bridge.Hash
import Mathlib.Tactic.IntervalCases

/-! # Blake2b-256: the Rust `jam_hash::blake2b` equals jam-lean's $\mathcal{H}$

`hash256_spec`: for every input, the Rust `hash256` returns, without panicking, the 32 octets of
`JAM.Blake2b.hash256`. `blake2b_hashRefines` restates it as `Bridge.HashRefines` of the
`Blake2b256` instance, the witness that discharges that hypothesis by theorem.

Proof internals: `toU` reads an Aeneas `u64` as a `UInt64` (the same 64-bit vector) and `vec` an
array of them as a `Vector`; they appear in no theorem statement outside this file's helper lemmas.
jam-lean is used only through `Spec.Blake2b`. -/

open Aeneas Aeneas.Std Result jam_hash Bridge

namespace Refines.JamHash.Blake2b

/-! ## Words and arrays -/

/-- An Aeneas `u64` as a `UInt64`: the same 64-bit vector. -/
def toU (x : U64) : UInt64 := UInt64.ofBitVec x.bv

theorem toU_wrapping_add (x y : U64) : toU (core.num.U64.wrapping_add x y) = toU x + toU y := by
  rfl

theorem toU_xor (x y : U64) : toU (x ^^^ y) = toU x ^^^ toU y := by
  rfl

@[step]
theorem rotr_spec (x : U64) (n : U32) (hn : 0 < n.val ∧ n.val < 64) :
    blake2b.rotr x n ⦃ y => toU y = JAM.Blake2b.rotr (toU x) (UInt64.ofNat n.val) ⦄ := by
  unfold blake2b.rotr
  step*
  apply UInt64.toBitVec_inj.mp
  have h1 : (UInt64.ofNat n.val).toBitVec.toNat % 64 = n.val := by
    simp; omega
  have h2 : (64 - UInt64.ofNat n.val).toBitVec.toNat % 64 = i1.val := by
    simp; omega
  simp only [toU, Spec.Blake2b.rotr_eq, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofBitVec, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.toNat_umod]
  rw [show (64 : BitVec 64).toNat = 64 from rfl, h2, h1, ← i_post1, ← i2_post1]
  rfl

def vec {n : Usize} (v : Std.Array U64 n) : Vector UInt64 n.val :=
  ⟨(v.val.map toU).toArray, by simp⟩

@[simp] theorem vec_getElem {n : Usize} (v : Std.Array U64 n) (i : Nat) (h : i < n.val) :
    (vec v)[i] = toU (v.val[i]'(by simpa using h)) := by
  simp [vec]

theorem vec_set {n : Usize} (v : Std.Array U64 n) (i : Usize) (x : U64) (h : i.val < n.val) :
    vec (v.set i x) = (vec v).set i.val (toU x) h := by
  apply Vector.ext; intro j hj
  simp [vec, Std.Array.set, List.getElem_set]

theorem toU_getElem {n : Usize} (v : Std.Array U64 n) (i : Nat) (h : i < v.val.length) :
    toU (v.val[i]) = (vec v)[i]'(by simpa using h) := by
  simp [vec]

theorem toU_of_xor {x y z : U64} (h : z.bv = x.bv ^^^ y.bv) : toU z = toU x ^^^ toU y := by
  simp only [toU, h]; rfl

@[step]
theorem mix_spec (v : Std.Array U64 16#usize) (a b c d : Usize) (x y : U64)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    blake2b.mix v a b c d x y ⦃ v' =>
      vec v' = JAM.Blake2b.mix (vec v) ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩ (toU x) (toU y) ⦄ := by
  unfold blake2b.mix
  step*
  rw [Spec.Blake2b.mix_eq]
  simp only [Fin.getElem_fin]
  simp only [v'_post, v7_post, v6_post, v5_post, v4_post, v3_post, v2_post, v1_post,
    vec_set, ha, hb, hc, hd, show (16#usize).val = 16 from rfl,
    i29_post, toU_of_xor i28_post1, i28_post, i27_post, i26_post, toU_getElem,
    i25_post, i24_post, i23_post, toU_wrapping_add,
    i22_post, toU_of_xor i21_post1, i20_post, i19_post,
    i18_post, i17_post, i16_post, i15_post,
    i14_post, toU_of_xor i13_post1, i12_post, i11_post,
    i10_post, i9_post, i8_post,
    i7_post, toU_of_xor i6_post1, i5_post, i4_post,
    i3_post, i2_post, i1_post, i_post]
  rfl

theorem toU_idx (m : Std.Array U64 16#usize) (i : Usize) (x : U64) (k : Fin 16)
    (hk : i.val = k.val) (hx : x = m.val[i.val]'(by have := k.isLt; simp; omega)) : toU x = (vec m)[k] := by
  subst hx; simp [vec, hk]

set_option maxHeartbeats 4000000 in
@[step]
theorem round_spec (v m : Std.Array U64 16#usize) (s : Std.Array U8 16#usize) (σ : Vector (Fin 16) 16)
    (hs : ∀ k (h : k < 16), (s.val[k]'(by simpa using h)).val = (σ[k]).val) :
    blake2b.round v m s ⦃ v' => vec v' = Spec.Blake2b.roundWith (vec m) σ (vec v) ⦄ := by
  unfold blake2b.round
  have h := fun k h => hs k h ▸ (σ[k]'h).isLt
  step*
  simp only [Spec.Blake2b.roundWith, v'_post, v7_post, v6_post, v5_post, v4_post, v3_post, v2_post, v1_post]
  have hcast : ∀ k (hk : k < 16),
      (UScalar.cast UScalarTy.Usize (s.val[k]'(by simpa using hk))).val = (σ[k]).val := by
    intro k hk
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt, hs k hk]
    have := h k hk
    have : (2:Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by simp [UScalarTy.numBits])
    omega
  rw [toU_idx m i1 i2 σ[0] (by rw [i1_post, i_post]; exact hcast 0 (by decide)) (by simp [i2_post]),
    toU_idx m i4 i5 σ[1] (by rw [i4_post, i3_post]; exact hcast 1 (by decide)) (by simp [i5_post]),
    toU_idx m i7 i8 σ[2] (by rw [i7_post, i6_post]; exact hcast 2 (by decide)) (by simp [i8_post]),
    toU_idx m i10 i11 σ[3] (by rw [i10_post, i9_post]; exact hcast 3 (by decide)) (by simp [i11_post]),
    toU_idx m i13 i14 σ[4] (by rw [i13_post, i12_post]; exact hcast 4 (by decide)) (by simp [i14_post]),
    toU_idx m i16 i17 σ[5] (by rw [i16_post, i15_post]; exact hcast 5 (by decide)) (by simp [i17_post]),
    toU_idx m i19 i20 σ[6] (by rw [i19_post, i18_post]; exact hcast 6 (by decide)) (by simp [i20_post]),
    toU_idx m i22 i23 σ[7] (by rw [i22_post, i21_post]; exact hcast 7 (by decide)) (by simp [i23_post]),
    toU_idx m i25 i26 σ[8] (by rw [i25_post, i24_post]; exact hcast 8 (by decide)) (by simp [i26_post]),
    toU_idx m i28 i29 σ[9] (by rw [i28_post, i27_post]; exact hcast 9 (by decide)) (by simp [i29_post]),
    toU_idx m i31 i32 σ[10] (by rw [i31_post, i30_post]; exact hcast 10 (by decide)) (by simp [i32_post]),
    toU_idx m i34 i35 σ[11] (by rw [i34_post, i33_post]; exact hcast 11 (by decide)) (by simp [i35_post]),
    toU_idx m i37 i38 σ[12] (by rw [i37_post, i36_post]; exact hcast 12 (by decide)) (by simp [i38_post]),
    toU_idx m i40 i41 σ[13] (by rw [i40_post, i39_post]; exact hcast 13 (by decide)) (by simp [i41_post]),
    toU_idx m i43 i44 σ[14] (by rw [i43_post, i42_post]; exact hcast 14 (by decide)) (by simp [i44_post]),
    toU_idx m i46 i47 σ[15] (by rw [i46_post, i45_post]; exact hcast 15 (by decide)) (by simp [i47_post])]
  rfl

  

/-! ## Message words -/

theorem toU_or (x y : U64) : toU (x ||| y) = toU x ||| toU y := rfl

theorem toU_of_shl8 {x z : U64} (h : z.bv = x.bv <<< 8) : toU z = toU x <<< 8 := by
  apply UInt64.toBitVec_inj.mp
  simp only [toU, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_shiftLeft, h, BitVec.shiftLeft_eq', BitVec.toNat_umod]
  rfl

theorem toU_toNat (x : U64) : (toU x).toNat = x.val := rfl

theorem toU_cast (b : U8) : toU (UScalar.cast .U64 b) = (UInt8.ofNat b.val).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have hb : b.val < 256 := by scalar_tac
  rw [toU_toNat, UScalar.cast_val_eq, UInt8.toNat_toUInt64, UInt8.toNat_ofNat_of_lt' hb]
  simp; omega

theorem toU_of_or {x y z : U64} (h : z.bv = x.bv ||| y.bv) : toU z = toU x ||| toU y := by
  simp only [toU, h]; rfl

/-- The octets of a block, as jam-lean reads them. -/
def octets (block : Std.Array U8 128#usize) (L : List UInt8) : Prop :=
  ∀ j (h : j < 128), L.getD j 0 = UInt8.ofNat (block.val[j]'(by simpa using h)).val

@[step]
theorem word_spec (block : Std.Array U8 128#usize) (i : Usize) (hi : i.val < 16) (L : List UInt8)
    (hL : octets block L) :
    blake2b.word block i ⦃ w => toU w = (JAM.Blake2b.words L)[i.val] ⦄ := by
  unfold blake2b.word
  have hc : ∀ (x : U8) (i1 : Usize) (n : Nat) (hn : i1.val = n) (hn' : n < 128)
      (hx : x = block.val[i1.val]'(by simp; omega)), toU (UScalar.cast .U64 x) = (L.getD n 0).toUInt64 := by
    intro x i1 n hn hn' hx
    rw [toU_cast, hL n hn', hx]; simp [hn]
  step*
  rw [Spec.Blake2b.words_getElem _ _ hi]
  simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons, List.foldr_nil]
  rw [toU_or, toU_of_shl8 i27_post1, toU_of_or w6_post1, toU_of_shl8 i23_post1, toU_of_or w5_post1,
    toU_of_shl8 i19_post1, toU_of_or w4_post1, toU_of_shl8 i15_post1, toU_of_or w3_post1,
    toU_of_shl8 i11_post1, toU_of_or w2_post1, toU_of_shl8 i7_post1, toU_of_or w1_post1,
    toU_of_shl8 i3_post1, w_post, i6_post, i10_post, i14_post, i18_post, i22_post, i26_post, i29_post,
    hc i2 i1 (8 * i.val + 7) (by omega) (by omega) i2_post,
    hc i5 i4 (8 * i.val + 6) (by omega) (by omega) i5_post,
    hc i9 i8 (8 * i.val + 5) (by omega) (by omega) i9_post,
    hc i13 i12 (8 * i.val + 4) (by omega) (by omega) i13_post,
    hc i17 i16 (8 * i.val + 3) (by omega) (by omega) i17_post,
    hc i21 i20 (8 * i.val + 2) (by omega) (by omega) i21_post,
    hc i25 i24 (8 * i.val + 1) (by omega) (by omega) i25_post,
    hc i28 o (8 * i.val + 0) (by omega) (by omega) i28_post]
  simp

set_option maxHeartbeats 4000000 in
@[step]
theorem words_spec (block : Std.Array U8 128#usize) (L : List UInt8) (hL : octets block L) :
    blake2b.words block ⦃ m => vec m = JAM.Blake2b.words L ⦄ := by
  unfold blake2b.words
  step*
  apply Vector.ext; intro j hj
  simp only [vec_getElem]
  have hj16 : j < 16 := by simpa using hj
  interval_cases j <;> simp [Std.Array.make, *]

theorem SIGMA_spec (r : Nat) (hr : r < 10) (k : Nat) (hk : k < 16) :
    ((blake2b.SIGMA.val[r]'(by simp; omega)).val[k]'(by simp; omega)).val =
      ((JAM.Blake2b.sigma[r]'hr)[k]'hk).val := by
  rw [Spec.Blake2b.sigma_eq]
  unfold blake2b.SIGMA
  interval_cases r <;> interval_cases k <;> rfl

theorem compress_loop_spec (m v : Std.Array U64 16#usize) (r : Usize) (hr : r.val ≤ 12) :
    blake2b.compress_loop m v r ⦃ v' =>
      vec v' = (List.range' r.val (12 - r.val)).foldl (Spec.Blake2b.roundAt (vec m)) (vec v) ⦄ := by
  unfold blake2b.compress_loop
  split
  · have hr10 : r.val % 10 < 10 := Nat.mod_lt _ (by decide)
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    step with round_spec v m a (JAM.Blake2b.sigma[r.val % 10]'hr10) (by
      intro k hk; rw [ha]; simp only [hi]; exact SIGMA_spec _ hr10 k hk) as ⟨v1, hv1⟩
    step as ⟨r1, hr1⟩
    step with compress_loop_spec m v1 r1 (by scalar_tac) as ⟨v', hv'⟩
    rw [hv', hv1, hr1, show 12 - r.val = (12 - (r.val + 1)) + 1 by scalar_tac, List.range'_succ,
      List.foldl_cons]
    rfl
  · have : 12 - r.val = 0 := by scalar_tac
    simp [this]
termination_by 12 - r.val
decreasing_by scalar_decr_tac

theorem vec_IV : vec blake2b.IV = JAM.Blake2b.iv := by
  rw [Spec.Blake2b.iv_eq]; unfold blake2b.IV; rfl

set_option maxHeartbeats 4000000 in
@[step]
theorem compress_spec (h : Std.Array U64 8#usize) (block : Std.Array U8 128#usize) (L : List UInt8)
    (hL : octets block L) (t : U64) (last : Bool) :
    blake2b.compress h block t last ⦃ h' => vec h' = JAM.Blake2b.compress (vec h) L t.val last ⦄ := by
  unfold blake2b.compress
  step with words_spec block L hL as ⟨m, hm⟩
  cases last
  · step*
    simp only [Bool.false_eq_true, ite_false, bind_tc_ok]
    step with compress_loop_spec m _ 0#usize (by simp) as ⟨v1, hv1⟩
    step*
    have ht1 : UInt64.ofNat (t.val % 2 ^ 64) = toU t := by
      apply UInt64.toNat_inj.mp; rw [toU_toNat]; simp
    have ht2 : UInt64.ofNat (t.val / 2 ^ 64) = 0 := by
      rw [Nat.div_eq_of_lt (by scalar_tac)]; rfl
    have hV : vec (index_mut_back i17) = (vec h ++ JAM.Blake2b.iv).set 12 ((vec h ++ JAM.Blake2b.iv)[12] ^^^ toU t) := by
      rw [← vec_IV, index_mut_back_post]
      apply Vector.ext; intro j hj
      have hj16 : j < 16 := by simpa using hj
      rw [vec_set _ _ _ (by simp)]
      simp only [Vector.getElem_set]
      split
      · subst_vars; simp [toU_of_xor i17_post1, Std.Array.make, vec, Vector.getElem_append]
      · interval_cases j <;> simp_all [Std.Array.make, vec, Vector.getElem_append]
    rw [Spec.Blake2b.compress_eq]
    simp only [ht1, ht2, UInt64.xor_zero, Vector.set_getElem_self, ← hm, Bool.false_eq_true, ite_false]
    rw [hV] at hv1
    simp only [show List.range 12 = List.range' 0 (12 - 0) from rfl, ← hv1]
    have e0 : toU i22 = (vec h)[0] ^^^ (vec v1)[0] ^^^ (vec v1)[8] := by
      rw [toU_of_xor i22_post1, toU_of_xor i20_post1, i18_post, i19_post, i21_post]; simp
    have e1 : toU i27 = (vec h)[1] ^^^ (vec v1)[1] ^^^ (vec v1)[9] := by
      rw [toU_of_xor i27_post1, toU_of_xor i25_post1, i23_post, i24_post, i26_post]; simp
    have e2 : toU i32 = (vec h)[2] ^^^ (vec v1)[2] ^^^ (vec v1)[10] := by
      rw [toU_of_xor i32_post1, toU_of_xor i30_post1, i28_post, i29_post, i31_post]; simp
    have e3 : toU i37 = (vec h)[3] ^^^ (vec v1)[3] ^^^ (vec v1)[11] := by
      rw [toU_of_xor i37_post1, toU_of_xor i35_post1, i33_post, i34_post, i36_post]; simp
    have e4 : toU i42 = (vec h)[4] ^^^ (vec v1)[4] ^^^ (vec v1)[12] := by
      rw [toU_of_xor i42_post1, toU_of_xor i40_post1, i38_post, i39_post, i41_post]; simp
    have e5 : toU i47 = (vec h)[5] ^^^ (vec v1)[5] ^^^ (vec v1)[13] := by
      rw [toU_of_xor i47_post1, toU_of_xor i45_post1, i43_post, i44_post, i46_post]; simp
    have e6 : toU i52 = (vec h)[6] ^^^ (vec v1)[6] ^^^ (vec v1)[14] := by
      rw [toU_of_xor i52_post1, toU_of_xor i50_post1, i48_post, i49_post, i51_post]; simp
    have e7 : toU i57 = (vec h)[7] ^^^ (vec v1)[7] ^^^ (vec v1)[15] := by
      rw [toU_of_xor i57_post1, toU_of_xor i55_post1, i53_post, i54_post, i56_post]; simp
    apply Vector.ext; intro j hj
    rcases j with _|_|_|_|_|_|_|_|j
    all_goals first
      | (exfalso; simp at hj; omega)
      | (simp only [vec, Std.Array.make, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
          List.getElem_cons_zero, List.getElem_cons_succ, Vector.getElem_ofFn]; simp only [vec] at *; simp [*])
  · step*
    simp only [ite_true]
    step as ⟨x18, hx18⟩
    step as ⟨x19, hx19, hx19'⟩
    step as ⟨v3, hv3⟩
    step with compress_loop_spec m v3 0#usize (by simp) as ⟨v1, hv1⟩
    step*
    have ht1 : UInt64.ofNat (t.val % 2 ^ 64) = toU t := by
      apply UInt64.toNat_inj.mp; rw [toU_toNat]; simp
    have ht2 : UInt64.ofNat (t.val / 2 ^ 64) = 0 := by
      rw [Nat.div_eq_of_lt (by scalar_tac)]; rfl
    have hV : vec (index_mut_back i17) = (vec h ++ JAM.Blake2b.iv).set 12 ((vec h ++ JAM.Blake2b.iv)[12] ^^^ toU t) := by
      rw [← vec_IV, index_mut_back_post]
      apply Vector.ext; intro j hj
      have hj16 : j < 16 := by simpa using hj
      rw [vec_set _ _ _ (by simp)]
      simp only [Vector.getElem_set]
      split
      · subst_vars; simp [toU_of_xor i17_post1, Std.Array.make, vec, Vector.getElem_append]
      · interval_cases j <;> simp_all [Std.Array.make, vec, Vector.getElem_append]
    have hV3 : vec v3 = ((vec h ++ JAM.Blake2b.iv).set 12 ((vec h ++ JAM.Blake2b.iv)[12] ^^^ toU t)).set 14
        (((vec h ++ JAM.Blake2b.iv).set 12 ((vec h ++ JAM.Blake2b.iv)[12] ^^^ toU t))[14] ^^^ 0xFFFFFFFFFFFFFFFF) := by
      rw [hv3, vec_set _ _ _ (by simp), toU_of_xor hx19', hx18, toU_getElem, hV]
      rfl
    rw [Spec.Blake2b.compress_eq]
    simp only [ht1, ht2, UInt64.xor_zero, Vector.set_getElem_self, ← hm, ite_true]
    rw [hV3] at hv1
    simp only [show List.range 12 = List.range' 0 (12 - 0) from rfl, ← hv1]
    have e0 : toU i22 = (vec h)[0] ^^^ (vec v1)[0] ^^^ (vec v1)[8] := by
      rw [toU_of_xor i22_post1, toU_of_xor i20_post1, i18_post, i19_post, i21_post]; simp
    have e1 : toU i27 = (vec h)[1] ^^^ (vec v1)[1] ^^^ (vec v1)[9] := by
      rw [toU_of_xor i27_post1, toU_of_xor i25_post1, i23_post, i24_post, i26_post]; simp
    have e2 : toU i32 = (vec h)[2] ^^^ (vec v1)[2] ^^^ (vec v1)[10] := by
      rw [toU_of_xor i32_post1, toU_of_xor i30_post1, i28_post, i29_post, i31_post]; simp
    have e3 : toU i37 = (vec h)[3] ^^^ (vec v1)[3] ^^^ (vec v1)[11] := by
      rw [toU_of_xor i37_post1, toU_of_xor i35_post1, i33_post, i34_post, i36_post]; simp
    have e4 : toU i42 = (vec h)[4] ^^^ (vec v1)[4] ^^^ (vec v1)[12] := by
      rw [toU_of_xor i42_post1, toU_of_xor i40_post1, i38_post, i39_post, i41_post]; simp
    have e5 : toU i47 = (vec h)[5] ^^^ (vec v1)[5] ^^^ (vec v1)[13] := by
      rw [toU_of_xor i47_post1, toU_of_xor i45_post1, i43_post, i44_post, i46_post]; simp
    have e6 : toU i52 = (vec h)[6] ^^^ (vec v1)[6] ^^^ (vec v1)[14] := by
      rw [toU_of_xor i52_post1, toU_of_xor i50_post1, i48_post, i49_post, i51_post]; simp
    have e7 : toU i57 = (vec h)[7] ^^^ (vec v1)[7] ^^^ (vec v1)[15] := by
      rw [toU_of_xor i57_post1, toU_of_xor i55_post1, i53_post, i54_post, i56_post]; simp
    apply Vector.ext; intro j hj
    rcases j with _|_|_|_|_|_|_|_|j
    all_goals first
      | (exfalso; simp at hj; omega)
      | (simp only [vec, Std.Array.make, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
          List.getElem_cons_zero, List.getElem_cons_succ, Vector.getElem_ofFn]; simp only [vec] at *; simp [*])


/-! ## Blocks, the block loop and the digest -/

theorem block_at_loop_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 128#usize) (j : Usize)
    (hlo : lo.val ≤ msg.length) (hj : j.val ≤ 128) (hb : ∀ k, j.val ≤ k → b.val.getD k 0#u8 = 0#u8) :
    blake2b.block_at_loop msg lo b j ⦃ b' =>
      ∀ k, k < 128 → b'.val.getD k 0#u8 = if k < j.val then b.val.getD k 0#u8 else msg.val.getD (lo.val + k) 0#u8 ⦄ := by
  unfold blake2b.block_at_loop
  split
  · simp only
    step as ⟨i1, hi1⟩
    split
    · step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      step with block_at_loop_spec msg lo a j1 hlo (by scalar_tac) (by
        intro k hk
        rw [ha]; simp only [Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
        exact hb k (by scalar_tac)) as ⟨b', hb'⟩
      rename_i k hk
      rw [hb' k hk]
      by_cases hkj : k < j.val
      · have : k < j1.val := by scalar_tac
        simp only [this, hkj, ite_true, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
      · by_cases hkj' : k = j.val
        · subst hkj'
          have : j.val < j1.val := by scalar_tac
          simp only [this, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), hi3]
          simp only [Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]
          simp only [Option.getD_some, hi2]
        · have : ¬ k < j1.val := by scalar_tac
          simp only [this, hkj, ite_false]
    · rw [WP.spec_ok]
      intro k hk
      split
      · rfl
      · have : msg.length ≤ lo.val + k := by scalar_tac
        rw [List.getD_eq_getElem?_getD (l := msg.val), List.getElem?_eq_none (by simpa using this)]
        simp only [Option.getD_none]
        exact hb k (by scalar_tac)
  · rw [WP.spec_ok]
    intro k hk
    have : k < j.val := by scalar_tac
    simp [this]
termination_by 128 - j.val
decreasing_by scalar_decr_tac

theorem getD_byteArr_extract (msg : Slice U8) (lo j : Nat) (hj : j < 128) :
    ((byteArr msg.val).extract lo (lo + 128)).toList.getD j 0 = UInt8.ofNat (msg.val.getD (lo + j) 0#u8).val := by
  rw [show byteArr msg.val = ByteArray.mk (msg.val.map fun b => UInt8.ofNat b.val).toArray from rfl,
    Spec.extract_toList_ofList, show lo + 128 - lo = 128 by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
    List.getElem?_map, List.getD_eq_getElem?_getD]
  cases msg.val[lo + j]? <;> rfl

theorem getD_repeat {α : Type} (n : Usize) (x : α) (k : Nat) : (Std.Array.repeat n x).val.getD k x = x := by
  rw [Std.Array.repeat_val, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

@[step]
theorem block_at_spec (msg : Slice U8) (lo : Usize) (hlo : lo.val ≤ msg.length) :
    blake2b.block_at msg lo ⦃ b => octets b ((byteArr msg.val).extract lo.val (lo.val + 128)).toList ⦄ := by
  unfold blake2b.block_at
  step with block_at_loop_spec msg lo (Std.Array.repeat 128#usize 0#u8) 0#usize hlo (by simp) (by
    intro k _; exact getD_repeat _ _ _) as ⟨b, hb⟩
  intro j hj
  have := hb j hj
  rw [ite_eq_right (by simp)] at this
  rw [getD_byteArr_extract _ _ _ hj, ← this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < b.val.length by simp; omega)]

/-- Block `k` of the message as jam-lean's `hash256` slices it. -/
abbrev jblock (msg : Slice U8) (k : Nat) : List UInt8 :=
  ((byteArr msg.val).extract (128 * k) (128 * k + 128)).toList

theorem cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := x.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits :=
    Nat.pow_le_pow_right (by decide) (by simp [UScalarTy.numBits])
  omega

theorem hash256_loop0_spec (msg : Slice U8) (h : Std.Array U64 8#usize) (bl k : Usize)
    (hbl : 128 * bl.val ≤ msg.length) (hk : k.val ≤ bl.val) :
    blake2b.hash256_loop0 msg h bl k ⦃ r => r.2 = bl ∧
      vec r.1 = (List.range' k.val (bl.val - k.val)).foldl
        (fun h j => JAM.Blake2b.compress h (jblock msg j) (128 * (j + 1)) false) (vec h) ⦄ := by
  unfold blake2b.hash256_loop0
  split
  · step as ⟨i, hi⟩
    step with block_at_spec msg i (by scalar_tac) as ⟨b, hb⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with compress_spec h b _ hb i3 false as ⟨h1, hh1⟩
    step with hash256_loop0_spec msg h1 bl i1 hbl (by scalar_tac) as ⟨r, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2, hh1, show bl.val - k.val = (bl.val - i1.val) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
    simp only [hi3, cast_u64_val, hi2, hi1, hi]
  · rw [WP.spec_ok]
    refine ⟨by scalar_tac, ?_⟩
    simp [show bl.val - k.val = 0 by scalar_tac]
termination_by bl.val - k.val
decreasing_by scalar_decr_tac

/-- Output octet `k` of jam-lean's `hash`, from the state `H`. -/
abbrev jbyte (H : Vector UInt64 8) (k : Nat) : UInt8 :=
  ((H[k / 8]?.getD 0) >>> (8 * (k % 8)).toUInt64).toUInt8

theorem byte_eq (x y : U64) (n : Nat) (hn : n < 64) (h : x.bv = y.bv >>> n) :
    UInt8.ofNat (UScalar.cast .U8 x).val = (toU y >>> n.toUInt64).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hx : x.val = y.val >>> n := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ushiftRight] using this
  rw [UInt8.toNat_ofNat', UScalar.cast_val_eq, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, toU_toNat, hx]
  simp [Nat.mod_eq_of_lt (show n < 64 from hn), UScalarTy.numBits]

theorem hash256_loop1_spec (h : Std.Array U64 8#usize) (out : Std.Array U8 32#usize) (j : Usize)
    (hj : j.val ≤ 32) :
    blake2b.hash256_loop1 h out j ⦃ out' => ∀ k, k < 32 →
      UInt8.ofNat (out'.val.getD k 0#u8).val =
        if k < j.val then UInt8.ofNat (out.val.getD k 0#u8).val else jbyte (vec h) k ⦄ := by
  unfold blake2b.hash256_loop1
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨i5, hi5⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with hash256_loop1_spec h a j1 (by scalar_tac) as ⟨out', hout'⟩
    rename_i k hk
    rw [hout' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi5,
          byte_eq i4 i1 i3.val (by scalar_tac) hi4']
        have h8 : j.val / 8 < 8 := by scalar_tac
        simp only [jbyte, hi3, hi2, hi1, hi, Vector.getElem?_eq_getElem h8, Option.getD_some]
        rw [vec_getElem]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by 32 - j.val
decreasing_by scalar_decr_tac

theorem byteArr_size (m : Slice U8) : (byteArr m.val).size = m.length := by
  simp [byteArr, ByteArray.size]

theorem before_last_spec (m : Slice U8) :
    (if m.len = 0#usize then ok 0#usize else do let i3 ← m.len - 1#usize; i3 / 128#usize) ⦃ bl =>
      bl.val = max 1 ((m.length + 127) / 128) - 1 ∧ 128 * bl.val ≤ m.length ⦄ := by
  split
  · rw [WP.spec_ok]
    have : m.length = 0 := by scalar_tac
    simp [this]
  · step*
    constructor <;> scalar_tac

set_option maxHeartbeats 2000000 in
/-- **$\mathcal{H}$**: for every input, the Rust `hash256` returns, without panicking, the 32 octets
    of jam-lean's Blake2b-256 `JAM.Blake2b.hash256`. No hypotheses. -/
theorem hash256_spec (m : Slice U8) :
    blake2b.hash256 m ⦃ b => byteArr b.val = JAM.Blake2b.hash256 (byteArr m.val) ⦄ := by
  unfold blake2b.hash256
  step as ⟨i, hi, hi'⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2'⟩
  step as ⟨a, ha⟩
  step with before_last_spec m as ⟨bl, hbl, hbl'⟩
  step with hash256_loop0_spec m a bl 0#usize hbl' (by simp) as ⟨h, k, hk, hh⟩
  step as ⟨i3, hi3⟩
  step with block_at_spec m i3 (by scalar_tac) as ⟨b, hb⟩
  step as ⟨i4, hi4⟩
  step with compress_spec h b _ hb i4 true as ⟨h1, hh1⟩
  step with hash256_loop1_spec h1 (Std.Array.repeat 32#usize 0#u8) 0#usize (by simp) as ⟨out, hout⟩
  have ha' : vec a = JAM.Blake2b.iv.set 0 (JAM.Blake2b.iv[0] ^^^ 0x01010000 ^^^ UInt64.ofNat 32) := by
    rw [ha, vec_set _ _ _ (by simp), ← vec_IV, toU_of_xor hi2', toU_of_xor hi', hi1, toU_getElem, UInt64.xor_assoc]
    rfl
  rw [Spec.Blake2b.hash256_eq]
  simp only
  rw [← ha', show (byteArr m.val).size = m.length from byteArr_size m, ← hbl, List.range_eq_range',
    show bl.val = bl.val - 0 by simp, ← hh, show 128 * (bl.val - 0) = i3.val by rw [hi3, hk]; simp,
    show m.length = i4.val by rw [hi4, cast_u64_val]; simp, ← hh1]
  apply ByteArray.ext
  simp only [byteArr]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  have hk32 : k < 32 := by simpa using hk2
  have := hout k hk32
  rw [ite_eq_right (by simp)] at this
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk1), Option.getD_some] at this
  exact this

theorem exists_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ v => p v ⦄) :
    ∃ v, x = ok v ∧ p v := by
  cases x using Result.cases with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- The Rust `Blake2b` instance of `jam_hash::Blake2b256` satisfies `Bridge.HashRefines`: the
    witness that discharges that hypothesis by theorem. -/
theorem blake2b_hashRefines : HashRefines blake2b.Blake2b.Insts.Jam_hashBlake2b256.hash256 :=
  fun m => exists_of_spec (hash256_spec m)

end Refines.JamHash.Blake2b
