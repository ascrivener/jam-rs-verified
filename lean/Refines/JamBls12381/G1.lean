import Refines.JamBls12381.Fq12

/-! # G1 (`crates/jam-bls12381/src/g1.rs`) against jam-lean's `JamCrypto.G1`

`JacRepr`, `AffRepr`: each coordinate represents (`FqRepr`) jam-lean's, and the identity flag is
the same. Componentwise, logic-free relations, like `PtRepr`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 Refines.JamCryptoField Spec.Bls12381 Bridge

/-- The Rust Jacobian point represents jam-lean's, coordinate by coordinate. -/
def JacRepr (P : g1.Jac) (p : JamCrypto.G1.Jac) : Prop :=
  FqRepr P.x p.x ∧ FqRepr P.y p.y ∧ FqRepr P.z p.z

/-- The Rust affine point represents jam-lean's: the coordinates, and the same identity flag. -/
def AffRepr (A : g1.Aff) (a : JamCrypto.G1.Aff) : Prop :=
  FqRepr A.x a.x ∧ FqRepr A.y a.y ∧ A.inf = a.inf

theorem beq_zero_true {v : Nat} (h : v = 0) : (v == 0) = true := by simp [h]
theorem beq_zero_false {v : Nat} (h : ¬ v = 0) : (v == 0) = false := by simp [h]

@[step] theorem jac_zero_spec : g1.jac_zero ⦃ c => JacRepr c JamCrypto.G1.Jac.zero ⦄ := by
  unfold g1.jac_zero
  step with fq_one_spec as ⟨o, ho⟩
  step with fq_zero_spec as ⟨z, hz⟩
  rw [jac_zero_eq]; exact ⟨ho, ho, hz⟩

@[step] theorem aff_to_jac_spec {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) :
    g1.aff_to_jac A ⦃ c => JacRepr c a.toJac ⦄ := by
  unfold g1.aff_to_jac
  rw [aff_toJac_eq, ← ha.2.2]
  split
  · exact jac_zero_spec
  · step with fq_one_spec as ⟨o, ho⟩
    exact ⟨ha.1, ha.2.1, ho⟩

@[step] theorem dbl_spec {P : g1.Jac} {p : JamCrypto.G1.Jac} (hp : JacRepr P p) :
    g1.dbl P ⦃ c => JacRepr c (JamCrypto.G1.dbl p) ⦄ := by
  obtain ⟨hx, hy, hz⟩ := hp
  unfold g1.dbl
  rw [dbl_eq]
  step with fq_is_zero_spec hz as ⟨b, hb⟩
  by_cases hz0 : p.z = 0
  · simp only [hb, hz0, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_or]
    exact jac_zero_spec
  · simp only [hb, hz0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hz0, Bool.false_or]
    step with fq_is_zero_spec hy as ⟨b1, hb1⟩
    by_cases hy0 : p.y = 0
    · simp only [hb1, hy0, decide_true, ↓reduceIte, beq_self_eq_true]
      exact jac_zero_spec
    · simp only [hb1, hy0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hy0]
      step with fq_sq_spec hx as ⟨a, ha⟩
      step with fq_sq_spec hy as ⟨b2, hb2⟩
      step with fq_sq_spec hb2 as ⟨c, hc⟩
      step with fq_add_spec hx hb2 as ⟨t, ht⟩
      step with fq_sq_spec ht as ⟨f, hf⟩
      step with fq_sub_spec hf ha as ⟨f1, hf1⟩
      step with fq_sub_spec hf1 hc as ⟨d0, hd0⟩
      step with fq_add_spec hd0 hd0 as ⟨d, hd⟩
      step with fq_add_spec ha ha as ⟨f2, hf2⟩
      step with fq_add_spec hf2 ha as ⟨e, he⟩
      step with fq_sq_spec he as ⟨f3, hf3⟩
      step with fq_add_spec hd hd as ⟨f4, hf4⟩
      step with fq_sub_spec hf3 hf4 as ⟨x3, hx3⟩
      step with fq_add_spec hc hc as ⟨c2, hc2⟩
      step with fq_add_spec hc2 hc2 as ⟨c4, hc4⟩
      step with fq_add_spec hc4 hc4 as ⟨c8, hc8⟩
      step with fq_sub_spec hd hx3 as ⟨f5, hf5⟩
      step with fq_mul_spec he hf5 as ⟨f6, hf6⟩
      step with fq_sub_spec hf6 hc8 as ⟨y3, hy3⟩
      step with fq_add_spec hy hy as ⟨f7, hf7⟩
      step with fq_mul_spec hf7 hz as ⟨z3, hz3⟩
      exact ⟨hx3, hy3, hz3⟩

@[step] theorem add_mixed_spec {P : g1.Jac} {p : JamCrypto.G1.Jac} {Q : g1.Aff} {q : JamCrypto.G1.Aff}
    (hp : JacRepr P p) (hq : AffRepr Q q) :
    g1.add_mixed P Q ⦃ c => JacRepr c (JamCrypto.G1.addMixed p q) ⦄ := by
  obtain ⟨hx, hy, hz⟩ := hp
  obtain ⟨gx, gy, gi⟩ := hq
  unfold g1.add_mixed
  rw [addMixed_eq, ← gi]
  split
  · simp only [WP.spec_ok]; exact ⟨hx, hy, hz⟩
  · step with fq_is_zero_spec hz as ⟨b, hb⟩
    by_cases hz0 : p.z = 0
    · simp only [hb, hz0, decide_true, ↓reduceIte, beq_self_eq_true]
      exact aff_to_jac_spec ⟨gx, gy, gi⟩
    · simp only [hb, hz0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hz0]
      step with fq_sq_spec hz as ⟨z1z1, hz1⟩
      replace hz1 : FqRepr z1z1 (maddZ1 p) := hz1
      step with fq_mul_spec gx hz1 as ⟨u2, hu2⟩
      step with fq_mul_spec gy hz as ⟨f, hf⟩
      step with fq_mul_spec hf hz1 as ⟨s2, hs2⟩
      step with fq_sub_spec hu2 hx as ⟨h, hh⟩
      replace hh : FqRepr h (maddH p q) := hh
      step with fq_sub_spec hs2 hy as ⟨r0, hr0⟩
      replace hr0 : FqRepr r0 (maddR0 p q) := hr0
      step with fq_add_spec hr0 hr0 as ⟨r, hr⟩
      replace hr : FqRepr r (maddR p q) := hr
      step with fq_is_zero_spec hh as ⟨b1, hb1⟩
      by_cases hh0 : maddH p q = 0
      · simp only [hb1, hh0, decide_true, ↓reduceIte, beq_self_eq_true]
        step with fq_is_zero_spec hr as ⟨b2, hb2⟩
        by_cases hr0' : maddR p q = 0
        · simp only [hb2, hr0', decide_true, ↓reduceIte, beq_self_eq_true]
          exact dbl_spec ⟨hx, hy, hz⟩
        · simp only [hb2, hr0', decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hr0']
          exact jac_zero_spec
      · simp only [hb1, hh0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hh0]
        step with fq_sq_spec hh as ⟨hh', hhh⟩
        replace hhh : FqRepr hh' (maddHH p q) := hhh
        step with fq_add_spec hhh hhh as ⟨hh2, hhh2⟩
        step with fq_add_spec hhh2 hhh2 as ⟨i, hi⟩
        replace hi : FqRepr i (maddI p q) := hi
        step with fq_mul_spec hh hi as ⟨j, hj⟩
        replace hj : FqRepr j (maddJ p q) := hj
        step with fq_mul_spec hx hi as ⟨v, hv⟩
        replace hv : FqRepr v (maddV p q) := hv
        step with fq_sq_spec hr as ⟨f1, hf1⟩
        step with fq_sub_spec hf1 hj as ⟨f2, hf2⟩
        step with fq_add_spec hv hv as ⟨f3, hf3⟩
        step with fq_sub_spec hf2 hf3 as ⟨x3, hx3⟩
        replace hx3 : FqRepr x3 (maddX p q) := hx3
        step with fq_mul_spec hy hj as ⟨yj, hyj⟩
        replace hyj : FqRepr yj (maddYJ p q) := hyj
        step with fq_sub_spec hv hx3 as ⟨f4, hf4⟩
        step with fq_mul_spec hr hf4 as ⟨f5, hf5⟩
        step with fq_add_spec hyj hyj as ⟨f6, hf6⟩
        step with fq_sub_spec hf5 hf6 as ⟨y3, hy3⟩
        replace hy3 : FqRepr y3 (maddY p q) := hy3
        step with fq_add_spec hz hh as ⟨f7, hf7⟩
        step with fq_sq_spec hf7 as ⟨f8, hf8⟩
        step with fq_sub_spec hf8 hz1 as ⟨f9, hf9⟩
        step with fq_sub_spec hf9 hhh as ⟨z3, hz3⟩
        replace hz3 : FqRepr z3 (maddZ p q) := hz3
        exact ⟨hx3, hy3, hz3⟩

@[step] theorem add_j_spec {P Q : g1.Jac} {p q : JamCrypto.G1.Jac} (hp : JacRepr P p) (hq : JacRepr Q q) :
    g1.add_j P Q ⦃ c => JacRepr c (JamCrypto.G1.addJ p q) ⦄ := by
  obtain ⟨hx, hy, hz⟩ := hp
  obtain ⟨gx, gy, gz⟩ := hq
  unfold g1.add_j
  rw [addJ_eq]
  step with fq_is_zero_spec hz as ⟨b, hb⟩
  by_cases hz0 : p.z = 0
  · simp only [hb, hz0, decide_true, ↓reduceIte, beq_self_eq_true, WP.spec_ok]
    exact ⟨gx, gy, gz⟩
  · simp only [hb, hz0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hz0]
    step with fq_is_zero_spec gz as ⟨b1, hb1⟩
    by_cases hq0 : q.z = 0
    · simp only [hb1, hq0, decide_true, ↓reduceIte, beq_self_eq_true, WP.spec_ok]
      exact ⟨hx, hy, hz⟩
    · simp only [hb1, hq0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hq0]
      step with fq_sq_spec hz as ⟨z1z1, hz1⟩
      step with fq_sq_spec gz as ⟨z2z2, hz2⟩
      step with fq_mul_spec hx hz2 as ⟨u1, hu1⟩
      step with fq_mul_spec gx hz1 as ⟨u2, hu2⟩
      step with fq_mul_spec hy gz as ⟨f, hf⟩
      step with fq_mul_spec hf hz2 as ⟨s1, hs1⟩
      step with fq_mul_spec gy hz as ⟨f1, hf1⟩
      step with fq_mul_spec hf1 hz1 as ⟨s2, hs2⟩
      step with fq_sub_spec hu2 hu1 as ⟨h, hh⟩
      step with fq_sub_spec hs2 hs1 as ⟨r0, hr0⟩
      step with fq_add_spec hr0 hr0 as ⟨r, hr⟩
      step with fq_is_zero_spec hh as ⟨b2, hb2⟩
      by_cases hh0 : addH p q = 0
      · simp only [addH, addZ1, addU1, addZ2] at hh0
        simp only [hb2, hh0, decide_true, ↓reduceIte]
        rw [beq_zero_true (show addH p q = 0 from hh0)]
        simp only [↓reduceIte]
        step with fq_is_zero_spec hr as ⟨b3, hb3⟩
        by_cases hr0' : addR p q = 0
        · simp only [addR, addR0, addZ1, addS1, addZ2] at hr0'
          simp only [hb3, hr0', decide_true, ↓reduceIte]
          rw [beq_zero_true (show addR p q = 0 from hr0')]
          exact dbl_spec ⟨hx, hy, hz⟩
        · simp only [addR, addR0, addZ1, addS1, addZ2] at hr0'
          simp only [hb3, hr0', decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [beq_zero_false (show ¬ addR p q = 0 from hr0')]
          exact jac_zero_spec
      · simp only [addH, addZ1, addU1, addZ2] at hh0
        simp only [hb2, hh0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [beq_zero_false (show ¬ addH p q = 0 from hh0)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        step with fq_add_spec hh hh as ⟨f2, hf2⟩
        step with fq_sq_spec hf2 as ⟨i, hi⟩
        step with fq_mul_spec hh hi as ⟨j, hj⟩
        step with fq_mul_spec hu1 hi as ⟨v, hv⟩
        step with fq_sq_spec hr as ⟨f3, hf3⟩
        step with fq_sub_spec hf3 hj as ⟨f4, hf4⟩
        step with fq_add_spec hv hv as ⟨f5, hf5⟩
        step with fq_sub_spec hf4 hf5 as ⟨x3, hx3⟩
        step with fq_mul_spec hs1 hj as ⟨sj, hsj⟩
        step with fq_sub_spec hv hx3 as ⟨f6, hf6⟩
        step with fq_mul_spec hr hf6 as ⟨f7, hf7⟩
        step with fq_add_spec hsj hsj as ⟨f8, hf8⟩
        step with fq_sub_spec hf7 hf8 as ⟨y3, hy3⟩
        step with fq_add_spec hz gz as ⟨f9, hf9⟩
        step with fq_sq_spec hf9 as ⟨f10, hf10⟩
        step with fq_sub_spec hf10 hz1 as ⟨f11, hf11⟩
        step with fq_sub_spec hf11 hz2 as ⟨f12, hf12⟩
        step with fq_mul_spec hf12 hh as ⟨z3, hz3⟩
        unfold addX addY addZ addSJ addV addJJ addI addR addR0 addH addS1 addU1 addZ1 addZ2
        exact ⟨hx3, hy3, hz3⟩

@[step] theorem neg_j_spec {P : g1.Jac} {p : JamCrypto.G1.Jac} (hp : JacRepr P p) :
    g1.neg_j P ⦃ c => JacRepr c (JamCrypto.G1.negJ p) ⦄ := by
  unfold g1.neg_j
  step with fq_neg_spec hp.2.1 as ⟨y, hy⟩
  rw [negJ_eq]; exact ⟨hp.1, hy, hp.2.2⟩

@[step] theorem aff_inf_spec : g1.aff_inf ⦃ c => AffRepr c ⟨0, 0, true⟩ ⦄ := by
  unfold g1.aff_inf
  step with fq_zero_spec as ⟨z, hz⟩
  exact ⟨hz, hz, rfl⟩

@[step] theorem to_aff_spec {P : g1.Jac} {p : JamCrypto.G1.Jac} (hp : JacRepr P p) :
    g1.to_aff P ⦃ c => AffRepr c p.toAff ⦄ := by
  obtain ⟨hx, hy, hz⟩ := hp
  unfold g1.to_aff
  rw [toAff_eq]
  step with fq_is_zero_spec hz as ⟨b, hb⟩
  by_cases hz0 : p.z = 0
  · simp only [hb, hz0, decide_true, ↓reduceIte, beq_self_eq_true]
    step with fq_zero_spec as ⟨z, hzz⟩
    exact ⟨hzz, hzz, rfl⟩
  · simp only [hb, hz0, decide_false, Bool.false_eq_true, ↓reduceIte, beq_zero_false hz0]
    step with fq_inv_euclid_spec hz as ⟨zi, hzi⟩
    step with fq_sq_spec hzi as ⟨zi2, hzi2⟩
    step with fq_mul_spec hx hzi2 as ⟨f, hf⟩
    step with fq_mul_spec hzi2 hzi as ⟨f1, hf1⟩
    step with fq_mul_spec hy hf1 as ⟨f2, hf2⟩
    exact ⟨hf, hf2, rfl⟩

@[step] theorem on_curve_spec {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) :
    g1.on_curve A ⦃ r => r = JamCrypto.G1.onCurve a ⦄ := by
  obtain ⟨hx, hy, hi⟩ := ha
  unfold g1.on_curve
  rw [onCurve_eq, ← hi]
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [h, Bool.false_or]
    step with fq_sq_spec hy as ⟨f, hf⟩
    step with fq_sq_spec hx as ⟨f1, hf1⟩
    step with fq_mul_spec hf1 hx as ⟨f2, hf2⟩
    step with fq_from_u64_spec 4#u64 as ⟨f3, hf3⟩
    step with fq_add_spec hf2 hf3 as ⟨f4, hf4⟩
    step with fq_eq_spec hf hf4 as ⟨r, hr⟩
    rw [hr, decide_eq_beq]

theorem smul_loop_spec {K : Usize} {P : g1.Jac} {p : JamCrypto.G1.Jac} (hp : JacRepr P p)
    (k : Std.Array U64 K) (n : Usize) (hn : n.val = (limbsVal k.val).log2 + 1)
    (hnK : n.val ≤ 64 * K.val) (acc : g1.Jac) (i : Usize) (hi : i.val ≤ n.val)
    (hacc : JacRepr acc ((List.range' 0 i.val).foldl (smulStep p (limbsVal k.val) n.val) JamCrypto.G1.Jac.zero)) :
    g1.smul_loop P k n acc i ⦃ c =>
      JacRepr c ((List.range' 0 n.val).foldl (smulStep p (limbsVal k.val) n.val) JamCrypto.G1.Jac.zero) ⦄ := by
  unfold g1.smul_loop
  split
  · have hin : i.val < n.val := by scalar_tac
    step with dbl_spec hacc as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with bit_n_spec k i2 (by scalar_tac) as ⟨b, hb⟩
    have hstep : (List.range' 0 (i.val + 1)).foldl (smulStep p (limbsVal k.val) n.val) JamCrypto.G1.Jac.zero =
        smulStep p (limbsVal k.val) n.val
          ((List.range' 0 i.val).foldl (smulStep p (limbsVal k.val) n.val) JamCrypto.G1.Jac.zero) i.val := by
      rw [List.range'_1_concat, List.foldl_append]; simp
    have hbit : (limbsVal k.val >>> (n.val - 1 - i.val)) % 2 = b.val := by
      rw [Nat.shiftRight_eq_div_pow, hb, hi2, hi1]
    generalize (List.range' 0 i.val).foldl (smulStep p (limbsVal k.val) n.val) JamCrypto.G1.Jac.zero = A at hacc ha1 hstep
    split
    · rename_i h1
      step with add_j_spec ha1 hp as ⟨a2, ha2⟩
      step as ⟨i4, hi4⟩
      apply smul_loop_spec hp k n hn hnK a2 i4 (by scalar_tac)
      rw [hi4, hstep]; unfold smulStep
      have : ((limbsVal k.val >>> (n.val - 1 - i.val)) % 2 == 1) = true := by rw [hbit, h1]; rfl
      rw [this]; exact ha2
    · rename_i h1
      step as ⟨i4, hi4⟩
      apply smul_loop_spec hp k n hn hnK a1 i4 (by scalar_tac)
      rw [hi4, hstep]; unfold smulStep
      have hb1 : b.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
      have : ((limbsVal k.val >>> (n.val - 1 - i.val)) % 2 == 1) = false := by rw [hbit]; simpa using hb1
      rw [this]; exact ha1
  · have : i.val = n.val := by scalar_tac
    rw [this] at hacc
    simp only [WP.spec_ok]; exact hacc
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- $[k]p$ for the integer $k$ (u64 limbs), as jam-lean's `G1.smul`. -/
@[step] theorem smul_spec {K : Usize} {P : g1.Jac} {p : JamCrypto.G1.Jac} (hp : JacRepr P p)
    (k : Std.Array U64 K) (hK : 0 < K.val) (hKm : 64 * K.val ≤ Usize.max) :
    g1.smul P k ⦃ c => JacRepr c (JamCrypto.G1.smul p (limbsVal k.val)) ⦄ := by
  unfold g1.smul
  step with log2_n_spec k hKm as ⟨l, hl⟩
  have hlt : l.val < 64 * K.val := by
    rw [hl]
    by_cases h0 : limbsVal k.val = 0
    · rw [h0]; simp; omega
    · exact (Nat.log2_lt h0).mpr (by have := limbsVal_lt k.val; simpa using this)
  step as ⟨n, hn⟩
  step with jac_zero_spec as ⟨z, hz⟩
  rw [smul_eq]
  have := smul_loop_spec hp k n (by rw [hn, hl]) (by scalar_tac) z 0#usize (by simp) (by simpa using hz)
  rw [show n.val = (limbsVal k.val).log2 + 1 by rw [hn, hl]] at this
  exact this

@[step] theorem in_subgroup_spec {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) :
    g1.in_subgroup A ⦃ r => r = JamCrypto.G1.inSubgroup a ⦄ := by
  unfold g1.in_subgroup
  rw [inSubgroup_eq, ← ha.2.2]
  split
  · rename_i h; simp [h]
  · rename_i h
    simp only [h, Bool.false_or]
    step with aff_to_jac_spec ha as ⟨j, hj⟩
    step with fr_modulus_spec as ⟨r, hr⟩
    step with smul_spec hj r (by simp) (by scalar_tac) as ⟨j1, hj1⟩
    rw [hr] at hj1
    step with fq_is_zero_spec hj1.2.2 as ⟨b, hb⟩
    rw [hb, decide_eq_beq]

end Refines.JamBls12381
