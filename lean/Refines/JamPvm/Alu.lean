import Generated.JamPvm.Funs
import Spec.JamPvm.Alu

/-! # The Rust register arithmetic refines jam-lean's (GP v0.8.1 §A.5)

Each theorem: a function of `crates/jam-pvm/src/alu.rs`, as translated by Aeneas, returns without
panicking (for every input) and computes `PVM.Exec.threeRegAlu op` of the operand values. The
proofs use jam-lean only through `Spec/JamPvm/Alu.lean`. -/

open Aeneas Aeneas.Std Result PVM

namespace Refines.JamPvmAlu

open jam_pvm Spec.Pvm

theorem two64 : (U64.size : Nat) = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem lt64 (x : U64) : x.val < 2 ^ 64 := by have := x.hBounds; simpa [U64.size, U64.numBits] using this

theorem add_64_spec (a b d : U64) :
    alu.add_64 a b ⦃ r => r.val = Exec.threeRegAlu .add64 a.val b.val d.val ⦄ := by
  unfold alu.add_64; simp [row_add64, two64]

theorem sub_64_spec (a b d : U64) :
    alu.sub_64 a b ⦃ r => r.val = Exec.threeRegAlu .sub64 a.val b.val d.val ⦄ := by
  unfold alu.sub_64; simp only [WP.spec_ok, core.num.U64.wrapping_sub_val_eq, row_sub64]
  have := b.hBounds; simp [U64.size, U64.numBits] at this ⊢; congr 1; omega

theorem mul_64_spec (a b d : U64) :
    alu.mul_64 a b ⦃ r => r.val = Exec.threeRegAlu .mul64 a.val b.val d.val ⦄ := by
  unfold alu.mul_64; simp [row_mul64, two64]

theorem val_bv (x : U64) : x.val = x.bv.toNat := rfl

theorem bv64 (x : U64) : BitVec.ofNat 64 x.val = x.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt64 x)]; rfl

theorem div_u_64_spec (a b d : U64) :
    alu.div_u_64 a b ⦃ r => r.val = Exec.threeRegAlu .divU64 a.val b.val d.val ⦄ := by
  unfold alu.div_u_64; rw [row_divU64]
  split
  · simp_all [core.num.U64.MAX]; rfl
  · have : b.val ≠ 0 := by scalar_tac
    step*; simp [*]

theorem rem_u_64_spec (a b d : U64) :
    alu.rem_u_64 a b ⦃ r => r.val = Exec.threeRegAlu .remU64 a.val b.val d.val ⦄ := by
  unfold alu.rem_u_64; rw [row_remU64]
  split
  · simp_all
  · have : b.val ≠ 0 := by scalar_tac
    step*; simp [*]

theorem shlo_l_64_spec (a b d : U64) :
    alu.shlo_l_64 a b ⦃ r => r.val = Exec.threeRegAlu .shloL64 a.val b.val d.val ⦄ := by
  unfold alu.shlo_l_64; rw [row_shloL64]
  step*

theorem shlo_r_64_spec (a b d : U64) :
    alu.shlo_r_64 a b ⦃ r => r.val = Exec.threeRegAlu .shloR64 a.val b.val d.val ⦄ := by
  unfold alu.shlo_r_64; rw [row_shloR64]
  step*

theorem and_spec (a b d : U64) :
    alu.and a b ⦃ r => r.val = Exec.threeRegAlu .and a.val b.val d.val ⦄ := by
  unfold alu.and; rw [row_and, bitwise_and _ _ (lt64 a) (lt64 b)]
  step*

theorem xor_spec (a b d : U64) :
    alu.xor a b ⦃ r => r.val = Exec.threeRegAlu .xor a.val b.val d.val ⦄ := by
  unfold alu.xor; rw [row_xor, bitwise_xor _ _ (lt64 a) (lt64 b)]
  step*

theorem or_spec (a b d : U64) :
    alu.or a b ⦃ r => r.val = Exec.threeRegAlu .or a.val b.val d.val ⦄ := by
  unfold alu.or; rw [row_or, bitwise_or _ _ (lt64 a) (lt64 b)]
  step*

theorem and_inv_spec (a b d : U64) :
    alu.and_inv a b ⦃ r => r.val = Exec.threeRegAlu .andInv a.val b.val d.val ⦄ := by
  unfold alu.and_inv; rw [row_andInv, bitwise_andInv _ _ (lt64 a) (lt64 b)]
  step*; subst_vars; rw [bv64, bv64]; rfl

theorem or_inv_spec (a b d : U64) :
    alu.or_inv a b ⦃ r => r.val = Exec.threeRegAlu .orInv a.val b.val d.val ⦄ := by
  unfold alu.or_inv; rw [row_orInv, bitwise_orInv _ _ (lt64 a) (lt64 b)]
  step*; subst_vars; rw [bv64, bv64]; rfl

theorem xnor_spec (a b d : U64) :
    alu.xnor a b ⦃ r => r.val = Exec.threeRegAlu .xnor a.val b.val d.val ⦄ := by
  unfold alu.xnor; rw [row_xnor, bitwise_xnor _ _ (lt64 a) (lt64 b)]
  step*; rw [bv64, bv64, ← i_post1]; rfl

theorem rot_l_64_spec (a b d : U64) :
    alu.rot_l_64 a b ⦃ r => r.val = Exec.threeRegAlu .rotL64 a.val b.val d.val ⦄ := by
  unfold alu.rot_l_64; rw [row_rotL64, rotl_eq _ _ (lt64 a)]
  step*
  have : i1.val = b.val % 64 := by rw [i1_post, UScalar.cast_val_eq, i_post]; simp; omega
  rw [bv64, val_bv]; simp only [core.num.U64.rotate_left, UScalar.rotate_left, this]

theorem rot_r_64_spec (a b d : U64) :
    alu.rot_r_64 a b ⦃ r => r.val = Exec.threeRegAlu .rotR64 a.val b.val d.val ⦄ := by
  unfold alu.rot_r_64; rw [row_rotR64, rotr_eq _ _ (lt64 a)]
  step*
  have : i1.val = b.val % 64 := by rw [i1_post, UScalar.cast_val_eq, i_post]; simp; omega
  rw [bv64, val_bv]; simp only [core.num.U64.rotate_right, UScalar.rotate_right, this]

theorem set_lt_u_spec (a b d : U64) :
    alu.set_lt_u a b ⦃ r => r.val = Exec.threeRegAlu .setLtU a.val b.val d.val ⦄ := by
  unfold alu.set_lt_u; rw [row_setLtU]
  split <;> simp_all <;> scalar_tac

theorem cmov_iz_spec (a b d : U64) :
    alu.cmov_iz a b d ⦃ r => r.val = Exec.threeRegAlu .cmovIz a.val b.val d.val ⦄ := by
  unfold alu.cmov_iz; rw [row_cmovIz]
  split <;> simp_all <;> scalar_tac

theorem cmov_nz_spec (a b d : U64) :
    alu.cmov_nz a b d ⦃ r => r.val = Exec.threeRegAlu .cmovNz a.val b.val d.val ⦄ := by
  unfold alu.cmov_nz; rw [row_cmovNz]
  split <;> simp_all <;> scalar_tac

theorem max_u_spec (a b d : U64) :
    alu.max_u a b ⦃ r => r.val = Exec.threeRegAlu .maxU a.val b.val d.val ⦄ := by
  unfold alu.max_u; rw [row_maxU]
  split <;> simp_all <;> scalar_tac

theorem min_u_spec (a b d : U64) :
    alu.min_u a b ⦃ r => r.val = Exec.threeRegAlu .minU a.val b.val d.val ⦄ := by
  unfold alu.min_u; rw [row_minU]
  split <;> simp_all <;> scalar_tac

theorem mul_upper_u_u_spec (a b d : U64) :
    alu.mul_upper_u_u a b ⦃ r => r.val = Exec.threeRegAlu .mulUpperUU a.val b.val d.val ⦄ := by
  unfold alu.mul_upper_u_u; rw [row_mulUpperUU]
  have ha := lt64 a; have hb := lt64 b
  step*

/-- $\mathcal{Z}_8$: the Rust `as i64` reading is jam-lean's `s64`. -/
theorem s64_spec (a : U64) : alu.s64 a ⦃ r => r.val = Exec.s64 a.val ⦄ := by
  unfold alu.s64
  step*
  rw [s64_eq _ (lt64 a), UScalar.hcast_val_eq]; rfl

attribute [local step] s64_spec

theorem set_lt_s_spec (a b d : U64) :
    alu.set_lt_s a b ⦃ r => r.val = Exec.threeRegAlu .setLtS a.val b.val d.val ⦄ := by
  unfold alu.set_lt_s; rw [row_setLtS]
  step*

theorem max_spec (a b d : U64) :
    alu.max a b ⦃ r => r.val = Exec.threeRegAlu .max a.val b.val d.val ⦄ := by
  unfold alu.max; rw [row_max]
  step*
  · have : max (Exec.s64 a.val) (Exec.s64 b.val) = Exec.s64 b.val := by scalar_tac
    rw [this, u64_s64 _ (lt64 b)]
  · have : max (Exec.s64 a.val) (Exec.s64 b.val) = Exec.s64 a.val := by scalar_tac
    rw [this, u64_s64 _ (lt64 a)]

theorem min_spec (a b d : U64) :
    alu.min a b ⦃ r => r.val = Exec.threeRegAlu .min a.val b.val d.val ⦄ := by
  unfold alu.min; rw [row_min]
  step*
  · have : min (Exec.s64 a.val) (Exec.s64 b.val) = Exec.s64 a.val := by scalar_tac
    rw [this, u64_s64 _ (lt64 a)]
  · have : min (Exec.s64 a.val) (Exec.s64 b.val) = Exec.s64 b.val := by scalar_tac
    rw [this, u64_s64 _ (lt64 b)]

theorem s64_min_iff (a : U64) : Exec.s64 a.val = -2 ^ 63 ↔ a.val = 2 ^ 63 := by
  rw [s64_eq _ (lt64 a), Int.bmod_def]; have := lt64 a; split <;> omega

theorem s64_neg1_iff (a : U64) : Exec.s64 a.val = -1 ↔ a.val = 2 ^ 64 - 1 := by
  rw [s64_eq _ (lt64 a), Int.bmod_def]; have := lt64 a; split <;> omega

theorem s64_zero_iff (a : U64) : Exec.s64 a.val = 0 ↔ a.val = 0 := by
  rw [s64_eq _ (lt64 a), Int.bmod_def]; have := lt64 a; split <;> omega

theorem s64_bounds (a : U64) : -2 ^ 63 ≤ Exec.s64 a.val ∧ Exec.s64 a.val < 2 ^ 63 := by
  rw [s64_eq _ (lt64 a), Int.bmod_def]; have := lt64 a; split <;> omega

theorem hcast_u64 (x : I64) : (IScalar.hcast .U64 x).val = Exec.u64 x.val := by
  rw [IScalar.hcast_val_eq, u64_eq]; rfl

theorem hcast128_u64 (x : I128) : (IScalar.hcast .U64 x).val = Exec.u64 x.val := by
  rw [IScalar.hcast_val_eq, u64_eq]; rfl

theorem shar_r_64_spec (a b d : U64) :
    alu.shar_r_64 a b ⦃ r => r.val = Exec.threeRegAlu .sharR64 a.val b.val d.val ⦄ := by
  unfold alu.shar_r_64; rw [row_sharR64, floorShift_eq]
  step*
  rw [hcast_u64]; simp_all

theorem max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl

theorem u64_eq_iff (x y : U64) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; scalar_tac

theorem div_s_64_spec (a b d : U64) :
    alu.div_s_64 a b ⦃ r => r.val = Exec.threeRegAlu .divS64 a.val b.val d.val ⦄ := by
  unfold alu.div_s_64; rw [row_divS64, divRtz_eq]
  have hmin := s64_min_iff a; have hneg := s64_neg1_iff b; have hz := s64_zero_iff b
  split
  · rename_i h; rw [u64_eq_iff] at h
    simp only [WP.spec_ok, max_val]; simp [h]
  · rename_i h; rw [u64_eq_iff] at h
    have hb0 : b.val ≠ 0 := by simpa using h
    simp only [hb0, ite_false]
    step as ⟨i, hi⟩
    have hi' : i.val = 2 ^ 63 := by rw [hi]; simp [U64.size, U64.numBits]
    by_cases hov : a.val = 2 ^ 63 ∧ b.val = 2 ^ 64 - 1
    · have h1 : a = i := by rw [u64_eq_iff, hi', hov.1]
      have h2 : b = core.num.U64.MAX := by rw [u64_eq_iff, max_val, hov.2]
      rw [if_pos (And.intro (hmin.mpr hov.1) (hneg.mpr hov.2))]
      simp only [h1, h2, ite_true, WP.spec_ok]
    · have hov' : ¬ (Exec.s64 a.val = -2 ^ 63 ∧ Exec.s64 b.val = -1) := by rw [hmin, hneg]; exact hov
      simp only [hov', ite_false]
      have hdiv : ∀ x y : I64, x.val = Exec.s64 a.val → y.val = Exec.s64 b.val →
          (do let z ← x / y; ok (IScalar.hcast .U64 z) : Result U64) ⦃ r =>
            r.val = Exec.u64 ((Exec.s64 a.val).tdiv (Exec.s64 b.val)) ⦄ := by
        intro x y hx hy
        have hy0 : y.val ≠ 0 := by rw [hy]; intro h0; exact hb0 (hz.mp h0)
        have hno : ¬ (x.val = IScalar.min .I64 ∧ y.val = -1) := by
          rw [hx, hy, IScalar.min_IScalarTy_I64_eq, I64.min_eq]
          intro ⟨h1, h2⟩; exact hov' ⟨by rw [h1]; norm_num, h2⟩
        obtain ⟨z, hz1, hz2⟩ := IScalar.div_spec hy0 hno
        rw [hz1]; simp [hcast_u64, hz2, hx, hy]
      split
      · split
        · rename_i h1 h2
          exfalso; apply hov; rw [u64_eq_iff] at h1 h2; rw [h1, hi', h2, max_val]; simp
        · step with s64_spec as ⟨x, hx⟩; step with s64_spec as ⟨y, hy⟩
          exact hdiv x y hx hy
      · step with s64_spec as ⟨x, hx⟩; step with s64_spec as ⟨y, hy⟩
        exact hdiv x y hx hy

theorem rem_s_64_spec (a b d : U64) :
    alu.rem_s_64 a b ⦃ r => r.val = Exec.threeRegAlu .remS64 a.val b.val d.val ⦄ := by
  unfold alu.rem_s_64; rw [row_remS64]
  have hmin := s64_min_iff a; have hneg := s64_neg1_iff b; have hz := s64_zero_iff b
  step as ⟨i, hi⟩
  have hi' : i.val = 2 ^ 63 := by rw [hi]; simp [U64.size, U64.numBits]
  have hrem : ∀ x y : I64, x.val = Exec.s64 a.val → y.val = Exec.s64 b.val → b.val ≠ 0 →
      (do let z ← x % y; ok (IScalar.hcast .U64 z) : Result U64) ⦃ r =>
        r.val = Exec.u64 (Num.smod (Exec.s64 a.val) (Exec.s64 b.val)) ⦄ := by
    intro x y hx hy hb0
    have hy0 : y.val ≠ 0 := by rw [hy]; intro h0; exact hb0 (hz.mp h0)
    step with IScalar.rem_spec x hy0 as ⟨z, hz1⟩
    rw [hcast_u64, hz1, hx, hy, smod_eq _ _ (by rw [← hy]; exact hy0)]
  by_cases hov : a.val = 2 ^ 63 ∧ b.val = 2 ^ 64 - 1
  · have h1 : a = i := by rw [u64_eq_iff, hi', hov.1]
    have h2 : b = core.num.U64.MAX := by rw [u64_eq_iff, max_val, hov.2]
    rw [if_pos (And.intro (hmin.mpr hov.1) (hneg.mpr hov.2))]
    simp only [h1, h2, ite_true, WP.spec_ok]; rfl
  · have hov' : ¬ (Exec.s64 a.val = -2 ^ 63 ∧ Exec.s64 b.val = -1) := by rw [hmin, hneg]; exact hov
    simp only [hov', ite_false]
    have hb_zero : b = 0#u64 → (ok a : Result U64) ⦃ r =>
        r.val = Exec.u64 (Num.smod (Exec.s64 a.val) (Exec.s64 b.val)) ⦄ := by
      intro h; rw [u64_eq_iff] at h
      have : Exec.s64 b.val = 0 := hz.mpr (by simpa using h)
      simp [this, Num.smod, u64_s64 _ (lt64 a)]
    split
    · split
      · rename_i h1 h2
        exfalso; apply hov; rw [u64_eq_iff] at h1 h2; rw [h1, hi', h2, max_val]; simp
      · split
        · rename_i h; exact hb_zero h
        · rename_i h; rw [u64_eq_iff] at h
          step with s64_spec as ⟨x, hx⟩; step with s64_spec as ⟨y, hy⟩
          exact hrem x y hx hy (by simpa using h)
    · split
      · rename_i h; exact hb_zero h
      · rename_i h; rw [u64_eq_iff] at h
        step with s64_spec as ⟨x, hx⟩; step with s64_spec as ⟨y, hy⟩
        exact hrem x y hx hy (by simpa using h)

theorem fdiv_shift (z : Int) : z.fdiv (2 ^ 64) = z >>> 64 := by
  rw [Int.shiftRight_eq_div_pow, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]; norm_cast

theorem mul_upper_s_s_spec (a b d : U64) :
    alu.mul_upper_s_s a b ⦃ r => r.val = Exec.threeRegAlu .mulUpperSS a.val b.val d.val ⦄ := by
  unfold alu.mul_upper_s_s; rw [row_mulUpperSS, fdiv_shift]
  have ha := s64_bounds a; have hb := s64_bounds b
  have hI : IScalar.min .I128 = -2 ^ 127 ∧ IScalar.max .I128 = 2 ^ 127 - 1 := by
    simp [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.min_eq, I128.max_eq]
  step with s64_spec as ⟨x, hx⟩
  step with IScalar.cast_inBounds_spec .I128 x (by rw [hI.1, hI.2, hx]; omega) as ⟨x1, hx1⟩
  step with s64_spec as ⟨y, hy⟩
  step with IScalar.cast_inBounds_spec .I128 y (by rw [hI.1, hI.2, hy]; omega) as ⟨y1, hy1⟩
  have hp : -2 ^ 126 ≤ Exec.s64 a.val * Exec.s64 b.val ∧ Exec.s64 a.val * Exec.s64 b.val ≤ 2 ^ 126 := by
    constructor <;> nlinarith
  step as ⟨p, hp1⟩
  step as ⟨q, hq, hq1⟩
  rw [hcast128_u64, hq, hp1, hx1, hy1, hx, hy]

theorem mul_upper_s_u_spec (a b d : U64) :
    alu.mul_upper_s_u a b ⦃ r => r.val = Exec.threeRegAlu .mulUpperSU a.val b.val d.val ⦄ := by
  unfold alu.mul_upper_s_u; rw [row_mulUpperSU, fdiv_shift]
  have ha := s64_bounds a; have hb := lt64 b
  have hI : IScalar.min .I128 = -2 ^ 127 ∧ IScalar.max .I128 = 2 ^ 127 - 1 := by
    simp [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.min_eq, I128.max_eq]
  step with s64_spec as ⟨x, hx⟩
  step with IScalar.cast_inBounds_spec .I128 x (by rw [hI.1, hI.2, hx]; omega) as ⟨x1, hx1⟩
  step with UScalar.hcast_inBounds_spec .I128 b (by rw [hI.2]; omega) as ⟨y1, hy1⟩
  have hb' : (0 : Int) ≤ b.val ∧ (b.val : Int) < 2 ^ 64 := by omega
  have hp : -2 ^ 127 ≤ Exec.s64 a.val * b.val ∧ Exec.s64 a.val * b.val ≤ 2 ^ 127 - 1 := by
    constructor <;> nlinarith
  step as ⟨p, hp1⟩
  step as ⟨q, hq, hq1⟩
  rw [hcast128_u64, hq, hp1, hx1, hy1, hx]

end Refines.JamPvmAlu
