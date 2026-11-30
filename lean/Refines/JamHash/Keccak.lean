import Refines.JamHash.Blake2b
import Spec.Keccak

/-! # Keccak-256: the Rust `jam_hash::keccak` equals jam-lean's $\mathcal{H}_K$

`keccak256_spec`: for every input, the Rust `keccak256` returns, without panicking, the 32 octets
of `JAM.Keccak.keccak256`. `keccak_keccakRefines` restates it as `Bridge.KeccakRefines` of the
`Keccak256` instance, the witness that discharges that hypothesis by theorem.

The proof follows jam-lean's structure step by step: θ (`theta_spec`), ρ∘π (`rho_pi_spec`), χ
(`chi_spec`), the round with ι (`round_spec`), the 24 rounds (`permute_spec`), absorbing a block
(`absorb_spec`), the full and padded blocks (`full_block_spec`, `last_block_spec`) and the sponge.
It reuses the proof internals of `Refines.JamHash.Blake2b` (`toU`, `vec`) and uses jam-lean only
through `Spec.Keccak`. -/

open Aeneas Aeneas.Std Result jam_hash Bridge Refines.JamHash.Blake2b

namespace Refines.JamHash.Keccak

theorem toU_at {n : Usize} (m : Std.Array U64 n) (i : Usize) (x : U64) (k : Nat) (hk : i.val = k)
    (hkn : k < n.val) (hx : x = m.val[i.val]'(by simp; omega)) : toU x = (vec m)[k] := by
  subst hx; simp [vec, hk]

@[step]
theorem rotl_spec (x : U64) (n : U32) (hn : n.val < 64) :
    keccak.rotl x n ⦃ y => toU y = JAM.Keccak.rotl (toU x) (UInt64.ofNat n.val) ⦄ := by
  unfold keccak.rotl
  rw [Spec.Keccak.rotl_eq]
  split
  · rename_i h0
    have : UInt64.ofNat n.val = 0 := by simp [show n.val = 0 by scalar_tac]
    simp [this]
  · rename_i h0
    have hn0 : n.val ≠ 0 := by scalar_tac
    have : ¬ UInt64.ofNat n.val = 0 := by
      intro h; apply hn0; have := congrArg UInt64.toNat h; simp at this; omega
    simp only [this, ite_false]
    step*
    apply UInt64.toBitVec_inj.mp
    have h1 : (UInt64.ofNat n.val).toBitVec.toNat % 64 = n.val := by simp; omega
    have h2 : (64 - UInt64.ofNat n.val).toBitVec.toNat % 64 = i1.val := by simp; omega
    simp only [toU, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_ofBitVec, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.toNat_umod]
    rw [show (64 : BitVec 64).toNat = 64 from rfl, h2, h1, ← i_post1, ← i2_post1]
    rfl

/-- Reading entry `k` of an updated array, through `toU`. -/
theorem toU_set_getElem {n : Usize} (m : Std.Array U64 n) (i : Usize) (v : U64) (k : Nat) (hk : k < n.val) :
    toU ((m.set i v).val[k]'(by simp; omega)) = if i.val = k then toU v else toU (m.val[k]'(by simp; omega)) := by
  simp only [Std.Array.set_val_eq, List.getElem_set]
  split <;> simp_all

theorem theta_loop0_spec (a : Std.Array U64 25#usize) (c : Std.Array U64 5#usize) (x : Usize)
    (hx : x.val ≤ 5) :
    keccak.theta_loop0 a c x ⦃ c' => ∀ j (hj : j < 5),
      toU (c'.val[j]'(by simp; omega)) =
        if j < x.val then toU (c.val[j]'(by simp; omega)) else (Spec.Keccak.thetaC (vec a))[j] ⦄ := by
  unfold keccak.theta_loop0
  split
  · step*
    rw [c'_post j j_post, a1_post, toU_set_getElem _ _ _ _ (by simpa using j_post)]
    by_cases hkx : j < x.val
    · simp [show j < x1.val by scalar_tac, hkx, show x.val ≠ j by omega]
    · by_cases hkx' : j = x.val
      · subst hkx'
        simp only [show x.val < x1.val by scalar_tac, ite_true, hkx, ite_false]
        rw [toU_of_xor i12_post1, toU_of_xor i9_post1, toU_of_xor i6_post1, toU_of_xor i3_post1,
          toU_at a x i x.val rfl (by scalar_tac) i_post, toU_at a i1 i2 (x.val + 5) (by scalar_tac) (by scalar_tac) i2_post,
          toU_at a i4 i5 (x.val + 10) (by scalar_tac) (by scalar_tac) i5_post,
          toU_at a i7 i8 (x.val + 15) (by scalar_tac) (by scalar_tac) i8_post,
          toU_at a i10 i11 (x.val + 20) (by scalar_tac) (by scalar_tac) i11_post]
        simp only [Spec.Keccak.thetaC, Vector.getElem_ofFn]
      · simp [show ¬ j < x1.val by scalar_tac, hkx, show x.val ≠ j by omega]
  · rw [WP.spec_ok]
    intro j hj
    simp [show j < x.val by scalar_tac]
termination_by 5 - x.val
decreasing_by scalar_decr_tac

theorem theta_loop1_spec (c d : Std.Array U64 5#usize) (x : Usize) (hx : x.val ≤ 5) :
    keccak.theta_loop1 c d x ⦃ d' => ∀ j (hj : j < 5),
      toU (d'.val[j]'(by simp; omega)) =
        if j < x.val then toU (d.val[j]'(by simp; omega)) else (Spec.Keccak.thetaD (vec c))[j] ⦄ := by
  unfold keccak.theta_loop1
  split
  · step*
    rw [d'_post j j_post, a_post, toU_set_getElem _ _ _ _ (by simpa using j_post)]
    by_cases hkx : j < x.val
    · simp [show j < i3.val by scalar_tac, hkx, show x.val ≠ j by omega]
    · by_cases hkx' : j = x.val
      · subst hkx'
        simp only [show x.val < i3.val by scalar_tac, ite_true, hkx, ite_false]
        rw [toU_of_xor i7_post1, i6_post, toU_at c i1 i2 ((x.val + 4) % 5) (by scalar_tac) (by simp; omega) i2_post,
          toU_at c i4 i5 ((x.val + 1) % 5) (by scalar_tac) (by simp; omega) i5_post]
        simp only [Spec.Keccak.thetaD, Vector.getElem_ofFn]
        rfl
      · simp [show ¬ j < i3.val by scalar_tac, hkx]
  · rw [WP.spec_ok]
    intro j hj
    simp [show j < x.val by scalar_tac]
termination_by 5 - x.val
decreasing_by scalar_decr_tac

theorem theta_loop2_spec (a : Std.Array U64 25#usize) (d : Std.Array U64 5#usize) (i : Usize)
    (hi : i.val ≤ 25) :
    keccak.theta_loop2 a d i ⦃ a' => ∀ j (hj : j < 25),
      toU (a'.val[j]'(by simp; omega)) =
        if j < i.val then toU (a.val[j]'(by simp; omega))
        else toU (a.val[j]'(by simp; omega)) ^^^ (vec d)[j % 5]'(by simp; omega) ⦄ := by
  unfold keccak.theta_loop2
  split
  · step*
    rw [a'_post j j_post, a1_post, toU_set_getElem _ _ _ _ (by simpa using j_post)]
    by_cases hkx : j < i.val
    · simp [show j < i5.val by scalar_tac, hkx, show i.val ≠ j by omega]
    · by_cases hkx' : j = i.val
      · subst hkx'
        simp only [show i.val < i5.val by scalar_tac, ite_true, hkx, ite_false]
        rw [toU_of_xor i4_post1, toU_at d i1 i2 (i.val % 5) (by scalar_tac) (by simp; omega) i2_post, i3_post]
      · simp [show ¬ j < i5.val by scalar_tac, hkx, show i.val ≠ j by omega]
  · rw [WP.spec_ok]
    intro j hj
    simp [show j < i.val by scalar_tac]
termination_by 25 - i.val
decreasing_by scalar_decr_tac

theorem vec_ext {n : Usize} (a : Std.Array U64 n) (v : Vector UInt64 n.val)
    (h : ∀ j (hj : j < n.val), toU (a.val[j]'(by simp; omega)) = v[j]) : vec a = v := by
  apply Vector.ext; intro j hj; rw [vec_getElem _ _ hj, h j hj]

@[step]
theorem theta_spec (a : Std.Array U64 25#usize) :
    keccak.theta a ⦃ a' => vec a' = Spec.Keccak.theta (vec a) ⦄ := by
  unfold keccak.theta
  step with theta_loop0_spec a (Std.Array.repeat 5#usize 0#u64) 0#usize (by simp) as ⟨c, hc⟩
  have hc' : vec c = Spec.Keccak.thetaC (vec a) := vec_ext _ _ fun j hj => by
    rw [hc j hj]; simp
  step with theta_loop1_spec c (Std.Array.repeat 5#usize 0#u64) 0#usize (by simp) as ⟨d, hd⟩
  have hd' : vec d = Spec.Keccak.thetaD (vec c) := vec_ext _ _ fun j hj => by
    rw [hd j hj]; simp
  step with theta_loop2_spec a d 0#usize (by simp) as ⟨a', ha'⟩
  apply vec_ext; intro j hj
  rw [ha' j hj, ite_eq_right (by simp), hd', hc']
  simp [Spec.Keccak.theta, vec]

theorem ROTATIONS_spec (k : Nat) (hk : k < 25) :
    UInt64.ofNat ((keccak.ROTATIONS.val[k]'(by simp; omega)).val) = (JAM.Keccak.rotations[k]'hk) ∧
      (keccak.ROTATIONS.val[k]'(by simp; omega)).val < 64 := by
  rw [Spec.Keccak.rotations_eq]
  unfold keccak.ROTATIONS
  interval_cases k <;> exact ⟨rfl, by simp [Std.Array.make]⟩

theorem vec_set_eq {n : Usize} (b : Std.Array U64 n) (i : Usize) (v : U64) (hi : i.val < n.val) :
    vec (b.set i v) = (vec b).setIfInBounds i.val (toU v) := by
  rw [vec_set _ _ _ hi]
  apply Vector.ext; intro j hj
  rw [Vector.getElem_set, Vector.getElem_setIfInBounds hj]

theorem rho_pi_loop0_loop0_spec (a b : Std.Array U64 25#usize) (x y : Usize) (hx : x.val < 5)
    (hy : y.val ≤ 5) :
    keccak.rho_pi_loop0_loop0 a b x y ⦃ b' =>
      vec b' = (List.range' y.val (5 - y.val)).foldl (Spec.Keccak.rhoPiStep (vec a) x.val) (vec b) ⦄ := by
  unfold keccak.rho_pi_loop0_loop0
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hr := ROTATIONS_spec (x.val + 5 * y.val) (by scalar_tac)
    step with rotl_spec i2 i4 (by rw [hi4]; simp only [hi3, hi]; exact hr.2) as ⟨i5, hi5⟩
    step*
    rw [b'_post, a1_post, vec_set_eq _ _ _ (by scalar_tac), show y1.val = y.val + 1 by scalar_tac,
      show 5 - y.val = (5 - (y.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
    congr 1
    simp only [Spec.Keccak.rhoPiStep, hi5, i11_post, i10_post, i9_post, i8_post, i7_post, i6_post]
    have hx5 : x.val + 5 * y.val < 25 := by scalar_tac
    rw [toU_at a i1 i2 (x.val + 5 * y.val) (by scalar_tac) hx5 hi2, hi4]
    simp only [hi3, hi, hr.1]
    have e1 : (vec a)[x.val + 5 * y.val]! = (vec a)[x.val + 5 * y.val]'hx5 := getElem!_pos _ _ _
    have e2 : JAM.Keccak.rotations[x.val + 5 * y.val]! = JAM.Keccak.rotations[x.val + 5 * y.val]'hx5 :=
      getElem!_pos _ _ _
    rw [e1, e2]
  · rw [WP.spec_ok]
    simp [show 5 - y.val = 0 by scalar_tac]
termination_by 5 - y.val
decreasing_by scalar_decr_tac

theorem rho_pi_loop0_spec (a b : Std.Array U64 25#usize) (x : Usize) (hx : x.val ≤ 5) :
    keccak.rho_pi_loop0 a b x ⦃ b' =>
      vec b' = (List.range' x.val (5 - x.val)).foldl
        (fun b x => (List.range 5).foldl (Spec.Keccak.rhoPiStep (vec a) x) b) (vec b) ⦄ := by
  unfold keccak.rho_pi_loop0
  split
  · step with rho_pi_loop0_loop0_spec a b x 0#usize (by scalar_tac) (by simp) as ⟨b1, hb1⟩
    step as ⟨x1, hx1⟩
    step with rho_pi_loop0_spec a b1 x1 (by scalar_tac) as ⟨b', hb'⟩
    rw [hb', hb1, show x1.val = x.val + 1 by scalar_tac]
    conv_rhs => rw [show 5 - x.val = (5 - (x.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
    simp only [List.range_eq_range', Nat.sub_zero]
  · rw [WP.spec_ok]
    simp [show 5 - x.val = 0 by scalar_tac]
termination_by 5 - x.val
decreasing_by scalar_decr_tac

theorem vec_repeat (n : Usize) : vec (Std.Array.repeat n 0#u64) = Vector.replicate n.val 0 := by
  apply Vector.ext; intro j hj
  simp [vec, Std.Array.repeat_val]; rfl

@[step]
theorem rho_pi_spec (a : Std.Array U64 25#usize) :
    keccak.rho_pi a ⦃ b => vec b = Spec.Keccak.rhoPi (vec a) ⦄ := by
  unfold keccak.rho_pi
  step with rho_pi_loop0_spec a _ 0#usize (by simp) as ⟨b, hb⟩
  rw [hb, vec_repeat]
  rfl

theorem toU_of_and {x y z : U64} (h : z.bv = x.bv &&& y.bv) : toU z = toU x &&& toU y := by
  simp only [toU, h]; rfl

theorem toU_not (x : U64) : toU (~~~ x) = ~~~ toU x := rfl

theorem chi_loop_spec (b a : Std.Array U64 25#usize) (i : Usize) (hi : i.val ≤ 25) :
    keccak.chi_loop b a i ⦃ a' => ∀ j (hj : j < 25),
      toU (a'.val[j]'(by simp; omega)) =
        if j < i.val then toU (a.val[j]'(by simp; omega)) else (Spec.Keccak.chi (vec b))[j] ⦄ := by
  unfold keccak.chi_loop
  split
  · step*
    rw [a'_post j j_post, a1_post, toU_set_getElem _ _ _ _ (by simpa using j_post)]
    by_cases hkx : j < i.val
    · simp [show j < i14.val by scalar_tac, hkx, show i.val ≠ j by omega]
    · by_cases hkx' : j = i.val
      · subst hkx'
        simp only [show i.val < i14.val by scalar_tac, ite_true, hkx, ite_false]
        have h5 : (i.val % 5 + 1) % 5 + 5 * (i.val / 5) < 25 := by omega
        have h10 : (i.val % 5 + 2) % 5 + 5 * (i.val / 5) < 25 := by omega
        rw [toU_of_xor i13_post1, toU_of_and i12_post1, i7_post, toU_not,
          toU_at b i i1 i.val rfl (by omega) i1_post,
          toU_at b i5 i6 ((i.val % 5 + 1) % 5 + 5 * (i.val / 5)) (by scalar_tac) h5 i6_post,
          toU_at b i10 i11 ((i.val % 5 + 2) % 5 + 5 * (i.val / 5)) (by scalar_tac) h10 i11_post]
        simp only [Spec.Keccak.chi, Vector.getElem_ofFn]
        rfl
      · simp [show ¬ j < i14.val by scalar_tac, hkx, show i.val ≠ j by omega]
  · rw [WP.spec_ok]
    intro j hj
    simp [show j < i.val by scalar_tac]
termination_by 25 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem chi_spec (b : Std.Array U64 25#usize) :
    keccak.chi b ⦃ a => vec a = Spec.Keccak.chi (vec b) ⦄ := by
  unfold keccak.chi
  step with chi_loop_spec b (Std.Array.repeat 25#usize 0#u64) 0#usize (by simp) as ⟨a, ha⟩
  exact vec_ext _ _ fun j hj => by rw [ha j hj]; simp

@[step]
theorem round_spec (a : Std.Array U64 25#usize) (r : U64) :
    keccak.round a r ⦃ a' => vec a' = JAM.Keccak.round (vec a) (toU r) ⦄ := by
  unfold keccak.round
  step*
  rw [Spec.Keccak.round_eq, ← a1_post, ← b_post, ← a2_post, a'_post, vec_set _ _ _ (by simp),
    toU_of_xor i1_post1, i_post, toU_getElem]
  rfl

theorem RC_spec (k : Nat) (hk : k < 24) :
    toU (keccak.RC.val[k]'(by simp; omega)) = JAM.Keccak.rc[k]! := by
  rw [Spec.Keccak.rc_eq]
  unfold keccak.RC
  interval_cases k <;> rfl

theorem permute_loop_spec (a : Std.Array U64 25#usize) (i : Usize) (hi : i.val ≤ 24) :
    keccak.permute_loop a i ⦃ a' =>
      vec a' = (List.range' i.val (24 - i.val)).foldl (fun a k => JAM.Keccak.round a (JAM.Keccak.rc[k]!)) (vec a) ⦄ := by
  unfold keccak.permute_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨a1, ha1⟩
    step as ⟨i2, hi2⟩
    step with permute_loop_spec a1 i2 (by scalar_tac) as ⟨a', ha'⟩
    rw [ha', ha1, show i2.val = i.val + 1 by scalar_tac,
      show 24 - i.val = (24 - (i.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons, hi1,
      RC_spec _ (by scalar_tac)]
  · rw [WP.spec_ok]
    simp [show 24 - i.val = 0 by scalar_tac]
termination_by 24 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem permute_spec (a : Std.Array U64 25#usize) :
    keccak.permute a ⦃ a' => vec a' = JAM.Keccak.permuteLanes (vec a) ⦄ := by
  unfold keccak.permute
  step with permute_loop_spec a 0#usize (by simp) as ⟨a', ha'⟩
  rw [ha', Spec.Keccak.permuteLanes_eq, List.range_eq_range']

/-- The octets of a 136-octet block, as jam-lean reads them. -/
def octets136 (block : Std.Array U8 136#usize) (L : List UInt8) : Prop :=
  ∀ j (h : j < 136), L.getD j 0 = UInt8.ofNat (block.val[j]'(by simpa using h)).val

@[step]
theorem lane_spec (block : Std.Array U8 136#usize) (i : Usize) (hi : i.val < 17) (L : List UInt8)
    (hL : octets136 block L) :
    keccak.lane block i ⦃ w => toU w = Spec.Keccak.laneOf L i.val ⦄ := by
  unfold keccak.lane
  have hc : ∀ (x : U8) (i1 : Usize) (n : Nat) (hn : i1.val = n) (hn' : n < 136)
      (hx : x = block.val[i1.val]'(by simp; omega)), toU (UScalar.cast .U64 x) = (L.getD n 0).toUInt64 := by
    intro x i1 n hn hn' hx
    rw [toU_cast, hL n hn', hx]; simp [hn]
  step*
  simp only [Spec.Keccak.laneOf, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons,
    List.foldr_nil]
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

theorem RATE_eq : keccak.RATE = 136#usize := by unfold keccak.RATE; rfl

theorem RATE_val : keccak.RATE.val = 136 := by rw [RATE_eq]; rfl

theorem absorb_loop_spec (a : Std.Array U64 25#usize) (block : Std.Array U8 136#usize) (L : List UInt8)
    (hL : octets136 block L) (i : Usize) (hi : i.val ≤ 17) :
    keccak.absorb_loop a block i ⦃ a' =>
      vec a' = (List.range' i.val (17 - i.val)).foldl
        (fun a k => a.setIfInBounds k (a[k]! ^^^ Spec.Keccak.laneOf L k)) (vec a) ⦄ := by
  unfold keccak.absorb_loop
  step as ⟨i1, hi1⟩
  have h17 : i1.val = 17 := by rw [hi1, RATE_val]
  split
  · step with lane_spec block i (by scalar_tac) L hL as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨a1, ha1⟩
    step as ⟨i5, hi5⟩
    step with absorb_loop_spec a1 block L hL i5 (by scalar_tac) as ⟨a', ha'⟩
    have hi25 : i.val < 25 := by scalar_tac
    rw [ha', ha1, vec_set_eq _ _ _ (by scalar_tac), show i5.val = i.val + 1 by scalar_tac,
      show 17 - i.val = (17 - (i.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons,
      toU_of_xor hi4', hi2, toU_at a i i3 i.val rfl hi25 hi3, getElem!_pos (vec a) i.val hi25]
  · rw [WP.spec_ok]
    simp [show 17 - i.val = 0 by scalar_tac]
termination_by 17 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem absorb_spec (a : Std.Array U64 25#usize) (block : Std.Array U8 136#usize) (L : List UInt8)
    (hL : octets136 block L) (hlen : L.length = 136) :
    keccak.absorb a block ⦃ a' => vec a' = JAM.Keccak.absorbLanes (vec a) L ⦄ := by
  unfold keccak.absorb
  step with absorb_loop_spec a block L hL 0#usize (by simp) as ⟨a1, ha1⟩
  step with permute_spec a1 as ⟨a', ha'⟩
  rw [ha', ha1, Spec.Keccak.absorbLanes_eq _ _ hlen]
  rfl

theorem full_block_loop_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 136#usize) (j : Usize)
    (hlo : lo.val + 136 ≤ msg.length) (hj : j.val ≤ 136) :
    keccak.full_block_loop msg lo b j ⦃ b' =>
      ∀ k, k < 136 → b'.val.getD k 0#u8 = if k < j.val then b.val.getD k 0#u8 else msg.val.getD (lo.val + k) 0#u8 ⦄ := by
  unfold keccak.full_block_loop
  split
  · rename_i hR
    have hj136 : j.val < 136 := by have := RATE_val; scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with full_block_loop_spec msg lo a j1 hlo (by scalar_tac) as ⟨b', hb'⟩
    rename_i k hk
    rw [hb' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
        simp only [hi]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    have : k < j.val := by have := RATE_val; scalar_tac
    simp [this]
termination_by 136 - j.val
decreasing_by scalar_decr_tac

/-- The octets of the message, as jam-lean's `msg.toList`. -/
abbrev mOctets (msg : Slice U8) : List UInt8 := msg.val.map fun b => UInt8.ofNat b.val

theorem getD_mOctets (msg : Slice U8) (n : Nat) :
    (mOctets msg).getD n 0 = UInt8.ofNat (msg.val.getD n 0#u8).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases msg.val[n]? <;> rfl

@[step]
theorem full_block_spec (msg : Slice U8) (lo : Usize) (hlo : lo.val + 136 ≤ msg.length) :
    keccak.full_block msg lo ⦃ b => octets136 b (((mOctets msg).drop lo.val).take 136) ⦄ := by
  unfold keccak.full_block
  step with full_block_loop_spec msg lo (Std.Array.repeat 136#usize 0#u8) 0#usize hlo (by simp) as ⟨b, hb⟩
  intro j hj
  have := hb j hj
  rw [ite_eq_right (by simp)] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    getD_mOctets, ← this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

theorem last_block_loop_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 136#usize) (rest j : Usize)
    (hrest : lo.val + rest.val = msg.length) (hr : rest.val < 136) (hj : j.val ≤ rest.val)
    (hb : ∀ k, j.val ≤ k → b.val.getD k 0#u8 = 0#u8) :
    keccak.last_block_loop msg lo b rest j ⦃ b' =>
      ∀ k, k < 136 → b'.val.getD k 0#u8 = if k < j.val then b.val.getD k 0#u8 else msg.val.getD (lo.val + k) 0#u8 ⦄ := by
  unfold keccak.last_block_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with last_block_loop_spec msg lo a rest j1 hrest hr (by scalar_tac) (by
        intro k hk
        rw [ha]; simp only [Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
        exact hb k (by scalar_tac)) as ⟨b', hb'⟩
    rename_i k hk
    rw [hb' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
        simp only [hi]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    split
    · rfl
    · have : msg.length ≤ lo.val + k := by scalar_tac
      rw [List.getD_eq_getElem?_getD (l := msg.val), List.getElem?_eq_none (by simpa using this)]
      simp only [Option.getD_none]
      exact hb k (by scalar_tac)
termination_by rest.val - j.val
decreasing_by scalar_decr_tac

/-- jam-lean's padded last block: the remaining octets, the domain octet, zeros, and `0x80` ORed into
    the final octet. -/
abbrev padded (rest : List UInt8) (domain : UInt8) : List UInt8 :=
  (rest ++ [domain] ++ List.replicate (136 - rest.length - 1) 0).set (136 - 1)
    ((if rest.length = 136 - 1 then domain else 0) ||| 0x80)

theorem ofNat_val_eq (x : U8) : UInt8.ofNat x.val = UInt8.ofBitVec x.bv := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat_of_lt' (show x.val < 256 by scalar_tac)]
  rfl

theorem ofNat_or (x y : U8) : UInt8.ofNat (x ||| y).val = UInt8.ofNat x.val ||| UInt8.ofNat y.val := by
  rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]; rfl

theorem padded_getD (R : List UInt8) (d : UInt8) (k : Nat) (hr : R.length < 136) (hk : k < 136) :
    (padded R d).getD k 0 =
      if k = 135 then ((if R.length = 135 then d else 0) ||| 0x80)
      else if k < R.length then R.getD k 0 else if k = R.length then d else 0 := by
  simp only [padded, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h135 : k = 135
  · subst h135; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      ite_true]
    rw [if_pos (by omega)]; rfl
  · simp only [show ¬ 136 - 1 = k by omega, h135, ite_false]
    rw [List.getElem?_append, List.getElem?_append]
    split_ifs <;> simp_all [List.getElem?_replicate]
    all_goals first | (exfalso; omega) | (rw [if_pos (by omega)]; rfl)

theorem getD_set (b : Std.Array U8 136#usize) (i : Usize) (v : U8) (k : Nat) (hi : i.val < 136) :
    (b.set i v).val.getD k 0#u8 = if i.val = k then v else b.val.getD k 0#u8 := by
  rw [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i h; subst h; rw [if_pos (by simp; omega)]; rfl
  · rw [← List.getD_eq_getElem?_getD]

theorem msg_getD_out (msg : Slice U8) (n : Nat) (h : msg.length ≤ n) : msg.val.getD n 0#u8 = 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem getElem_eq_getD (b : Std.Array U8 136#usize) (k : Nat) (hk : k < 136) :
    b.val[k]'(by simp; omega) = b.val.getD k 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

@[step]
theorem last_block_spec (msg : Slice U8) (lo : Usize) (domain : U8) (hlo : lo.val ≤ msg.length)
    (hr : msg.length - lo.val < 136) :
    keccak.last_block msg lo domain ⦃ b =>
      octets136 b (padded ((mOctets msg).drop lo.val) (UInt8.ofNat domain.val)) ⦄ := by
  unfold keccak.last_block
  simp only
  step as ⟨rest, hrest⟩
  step with last_block_loop_spec msg lo (Std.Array.repeat 136#usize 0#u8) rest 0#usize (by scalar_tac)
    (by scalar_tac) (by simp) (fun k _ => getD_repeat _ _ _) as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  rw [RATE_eq]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, hi3'⟩
  step as ⟨b3, hb3⟩
  have hi1' : i1.val = 135 := by rw [hi1]
  have hrest' : rest.val < 136 := by scalar_tac
  intro k hk
  have hlen : msg.length = lo.val + rest.val := by scalar_tac
  have hR : ((mOctets msg).drop lo.val).length = rest.val := by
    rw [List.length_drop, List.length_map, show msg.val.length = msg.length from rfl]; omega
  have hb1' : ∀ k, k < 136 → b1.val.getD k 0#u8 = msg.val.getD (lo.val + k) 0#u8 := fun k hk => by
    rw [hb1 k hk, ite_eq_right (by simp)]
  have hgetb2 : ∀ k, k < 136 → b2.val.getD k 0#u8 =
      if rest.val = k then domain else msg.val.getD (lo.val + k) 0#u8 := fun k hk => by
    rw [hb2, getD_set _ _ _ _ hrest', hb1' k hk]
  rw [padded_getD _ _ _ (by rw [hR]; exact hrest') hk, hR, getElem_eq_getD _ _ hk, hb3,
    getD_set _ _ _ _ (by omega), hi1']
  by_cases h135 : k = 135
  · subst h135
    have hi3e : i3 = i2 ||| 128#u8 := UScalar.eq_of_val_eq hi3
    rw [if_pos rfl, if_pos rfl, hi3e, ofNat_or, hi2, getElem_eq_getD _ _ (by omega), hi1', hgetb2 135 (by omega)]
    by_cases hr135 : rest.val = 135
    · rw [if_pos hr135, if_pos hr135]; rfl
    · rw [if_neg hr135, if_neg hr135, msg_getD_out _ _ (by omega)]; rfl
  · rw [if_neg h135, if_neg (Ne.symm h135), hgetb2 k hk]
    by_cases hkr : k < rest.val
    · rw [if_pos hkr, if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, getD_mOctets]
    · rw [if_neg hkr]
      by_cases hkr' : k = rest.val
      · rw [if_pos hkr', if_pos hkr'.symm]
      · rw [if_neg hkr', if_neg (Ne.symm hkr'), msg_getD_out _ _ (by omega)]; rfl

theorem sponge256_loop0_spec (msg : Slice U8) (a : Std.Array U64 25#usize) (full k : Usize)
    (hfull : 136 * full.val ≤ msg.length) (hk : k.val ≤ full.val) :
    keccak.sponge256_loop0 msg a full k ⦃ a' =>
      vec a' = (List.range' k.val (full.val - k.val)).foldl
        (fun a k => JAM.Keccak.absorbLanes a (((mOctets msg).drop (136 * k)).take 136)) (vec a) ⦄ := by
  unfold keccak.sponge256_loop0
  split
  · rw [RATE_eq]
    step as ⟨i, hi⟩
    step with full_block_spec msg i (by scalar_tac) as ⟨b, hb⟩
    step with absorb_spec a b _ hb (by simp; scalar_tac) as ⟨a1, ha1⟩
    step as ⟨k1, hk1⟩
    step with sponge256_loop0_spec msg a1 full k1 hfull (by scalar_tac) as ⟨a', ha'⟩
    rw [ha', ha1, show k1.val = k.val + 1 by scalar_tac,
      show full.val - k.val = (full.val - (k.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons, hi]
  · rw [WP.spec_ok]
    simp [show full.val - k.val = 0 by scalar_tac]
termination_by full.val - k.val
decreasing_by scalar_decr_tac

/-- Output octet `k` of jam-lean's sponge, from the state `A`. -/
abbrev kbyte (A : Vector UInt64 25) (k : Nat) (hk : k < 32) : UInt8 :=
  (A[k / 8]'(by omega) >>> (8 * (k % 8)).toUInt64).toUInt8

theorem sponge256_loop1_spec (a : Std.Array U64 25#usize) (out : Std.Array U8 32#usize) (j : Usize)
    (hj : j.val ≤ 32) :
    keccak.sponge256_loop1 a out j ⦃ out' => ∀ k (hk : k < 32),
      UInt8.ofNat (out'.val.getD k 0#u8).val =
        if k < j.val then UInt8.ofNat (out.val.getD k 0#u8).val else kbyte (vec a) k hk ⦄ := by
  unfold keccak.sponge256_loop1
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨i5, hi5⟩
    step as ⟨a1, ha1⟩
    step as ⟨j1, hj1⟩
    step with sponge256_loop1_spec a a1 j1 (by scalar_tac) as ⟨out', hout'⟩
    rename_i k hk
    rw [hout' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha1, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha1, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi5,
          byte_eq i4 i1 i3.val (by scalar_tac) hi4']
        simp only [kbyte, hi3, hi2]
        rw [toU_at a i i1 (j.val / 8) (by scalar_tac) (by simp; omega) hi1]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    simp [show k < j.val by scalar_tac]
termination_by 32 - j.val
decreasing_by scalar_decr_tac

set_option maxHeartbeats 2000000 in
/-- **$\mathcal{H}_K$**: for every input, the Rust `keccak256` returns, without panicking, the 32 octets
    of jam-lean's Keccak-256 `JAM.Keccak.keccak256`. No hypotheses. -/
theorem keccak256_spec (m : Slice U8) :
    keccak.keccak256 m ⦃ b => byteArr b.val = JAM.Keccak.keccak256 (byteArr m.val) ⦄ := by
  unfold keccak.keccak256 keccak.sponge256
  rw [RATE_eq]
  simp only
  step as ⟨full, hfull⟩
  step with sponge256_loop0_spec m _ full 0#usize (by scalar_tac) (by simp) as ⟨a1, ha1⟩
  step as ⟨i1, hi1⟩
  have hml : m.len.val = m.val.length := by simp
  have hlen : m.val.length = 136 * full.val + m.val.length % 136 := by
    have := Nat.div_add_mod m.val.length 136; rw [hfull, hml]; omega
  have hmod : m.val.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have hrest : m.length - i1.val < 136 := by
    show m.val.length - i1.val < 136; rw [hi1]; omega
  step with last_block_spec m i1 1#u8 (by show i1.val ≤ m.val.length; rw [hi1]; omega) hrest as ⟨b, hb⟩
  step with absorb_spec a1 b _ hb (by simp; omega) as ⟨a2, ha2⟩
  step with sponge256_loop1_spec a2 (Std.Array.repeat 32#usize 0#u8) 0#usize (by simp) as ⟨out, hout⟩
  have key : (mOctets m).length / 136 = full.val := by simp only [List.length_map]; rw [hfull, hml]
  rw [vec_repeat] at ha1
  have ha1' : List.foldl (fun a k => JAM.Keccak.absorbLanes a (List.take 136 (List.drop (136 * k) (mOctets m))))
      (Vector.replicate 25 0) (List.range full.val) = vec a1 := by
    rw [ha1, List.range_eq_range']; rfl
  have ha2' : JAM.Keccak.absorbLanes (vec a1) ((List.drop i1.val (mOctets m) ++ [1] ++
      List.replicate (136 - (List.drop i1.val (mOctets m)).length - 1) 0).set (136 - 1)
      ((if (List.drop i1.val (mOctets m)).length = 136 - 1 then 1 else 0) ||| 128)) = vec a2 := by
    rw [ha2]; rfl
  rw [Spec.Keccak.keccak256_eq]
  simp only [show (byteArr m.val).toList = mOctets m from Spec.toList_ofList _, key, ← hi1, ha1', ha2']
  apply ByteArray.ext
  simp only [byteArr]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  have hk32 : k < 32 := by simpa using hk2
  have := hout k hk32
  rw [ite_eq_right (by simp)] at this
  rw [List.getElem_map, List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk1), Option.getD_some] at this
  exact this

/-- The Rust `Keccak` instance of `jam_hash::Keccak256` satisfies `Bridge.KeccakRefines`: the
    witness that discharges that hypothesis by theorem. -/
theorem keccak_keccakRefines : KeccakRefines keccak.Keccak.Insts.Jam_hashKeccak256.keccak256 :=
  fun m => exists_of_spec (keccak256_spec m)

end Refines.JamHash.Keccak

