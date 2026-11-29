import Generated.JamPvm.Funs
import Spec.JamPvm.Alu
import Bridge.JamPvm.Instr
import Refines.JamPvm.Operands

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

/-! ## 32-bit rows -/

attribute [local step] Refines.JamPvm.sext_spec

theorem cast32 (x : U64) : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by
  simp [UScalar.cast_val_eq, UScalarTy.numBits]

theorem cast64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  simp [UScalar.cast_val_eq, UScalarTy.numBits]; have := x.hBounds; simp [U32.size, U32.numBits] at this; omega

theorem cast32_bv (x : U64) : (UScalar.cast .U32 x).bv = BitVec.ofNat 32 x.val := by
  apply BitVec.eq_of_toNat_eq
  have := cast32 x
  simp only [UScalar.val] at this
  simp only [BitVec.toNat_ofNat, this]; rfl

theorem add_32_spec (a b d : U64) :
    alu.add_32 a b ⦃ r => r.val = Exec.threeRegAlu .add32 a.val b.val d.val ⦄ := by
  unfold alu.add_32; rw [row_add32]
  step*
  simp_all [cast32, cast64, U32.size, U32.numBits, Nat.add_mod]

theorem sub_32_spec (a b d : U64) :
    alu.sub_32 a b ⦃ r => r.val = Exec.threeRegAlu .sub32 a.val b.val d.val ⦄ := by
  unfold alu.sub_32; rw [row_sub32]
  step*
  simp_all [cast32, cast64, U32.size, U32.numBits]
  have := Nat.mod_lt b.val (show 0 < 4294967296 by decide)
  congr 2; omega

theorem mul_32_spec (a b d : U64) :
    alu.mul_32 a b ⦃ r => r.val = Exec.threeRegAlu .mul32 a.val b.val d.val ⦄ := by
  unfold alu.mul_32; rw [row_mul32]
  step*
  simp_all [cast32, cast64, U32.size, U32.numBits, Nat.mul_mod]

theorem u32_eq_zero (y : U32) : y = 0#u32 ↔ y.val = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; scalar_tac

theorem div_u_32_spec (a b d : U64) :
    alu.div_u_32 a b ⦃ r => r.val = Exec.threeRegAlu .divU32 a.val b.val d.val ⦄ := by
  unfold alu.div_u_32; rw [row_divU32]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hx' : x.val = a.val % 2 ^ 32 := by rw [hx, cast32]
  have hy' : y.val = b.val % 2 ^ 32 := by rw [hy, cast32]
  split
  · rename_i h; rw [u32_eq_zero, hy'] at h; simp only [WP.spec_ok, h, ite_true, max_val]
  · rename_i h; rw [u32_eq_zero, hy'] at h
    simp only [h, ite_false]
    step*

theorem rem_u_32_spec (a b d : U64) :
    alu.rem_u_32 a b ⦃ r => r.val = Exec.threeRegAlu .remU32 a.val b.val d.val ⦄ := by
  unfold alu.rem_u_32; rw [row_remU32]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hx' : x.val = a.val % 2 ^ 32 := by rw [hx, cast32]
  have hy' : y.val = b.val % 2 ^ 32 := by rw [hy, cast32]
  split
  · rename_i h; rw [u32_eq_zero, hy'] at h; simp only [h, ite_true]
    step*
  · rename_i h; rw [u32_eq_zero, hy'] at h
    simp only [h, ite_false]
    step*

theorem shlo_l_32_spec (a b d : U64) :
    alu.shlo_l_32 a b ⦃ r => r.val = Exec.threeRegAlu .shloL32 a.val b.val d.val ⦄ := by
  unfold alu.shlo_l_32; rw [row_shloL32]
  step*
  simp_all [cast32, cast64, U32.size, U32.numBits, Nat.shiftLeft_eq, Nat.mul_mod]

theorem shlo_r_32_spec (a b d : U64) :
    alu.shlo_r_32 a b ⦃ r => r.val = Exec.threeRegAlu .shloR32 a.val b.val d.val ⦄ := by
  unfold alu.shlo_r_32; rw [row_shloR32]
  step*

theorem rot_l_32_spec (a b d : U64) :
    alu.rot_l_32 a b ⦃ r => r.val = Exec.threeRegAlu .rotL32 a.val b.val d.val ⦄ := by
  unfold alu.rot_l_32; rw [row_rotL32, rotl32_eq]
  step*
  have h2 : i2.val = b.val % 32 := by rw [i2_post, UScalar.cast_val_eq, i1_post]; simp; omega
  rw [r_post, i4_post, cast64, i3_post]
  simp only [core.num.U32.rotate_left, UScalar.rotate_left, h2, i_post, cast32_bv]; rfl

theorem rot_r_32_spec (a b d : U64) :
    alu.rot_r_32 a b ⦃ r => r.val = Exec.threeRegAlu .rotR32 a.val b.val d.val ⦄ := by
  unfold alu.rot_r_32; rw [row_rotR32, rotr32_eq]
  step*
  have h2 : i2.val = b.val % 32 := by rw [i2_post, UScalar.cast_val_eq, i1_post]; simp; omega
  rw [r_post, i4_post, cast64, i3_post]
  simp only [core.num.U32.rotate_right, UScalar.rotate_right, h2, i_post, cast32_bv]; rfl

/-- $\mathcal{Z}_4(a \bmod 2^{32})$: the Rust `as u32 as i32`. -/
theorem s32_spec (a : U64) : alu.s32 a ⦃ r => r.val = Num.signed 4 (a.val % 2 ^ 32) ⦄ := by
  unfold alu.s32
  step*
  rw [s32_eq, UScalar.hcast_val_eq, i_post, cast32]
  simp only [Int.bmod_def]; push_cast
  have := Nat.mod_lt a.val (show 0 < 2 ^ 32 by decide)
  simp [IScalarTy.numBits]

/-- $\mathcal{Z}_8^{-1}$ of a signed 32-bit value: the Rust `as i64 as u64`. -/
theorem u64_of_i32_spec (x : I32) : alu.u64_of_i32 x ⦃ r => r.val = Exec.u64 x.val ⦄ := by
  unfold alu.u64_of_i32
  have := x.hmin; have := x.hmax
  step with IScalar.cast_inBounds_spec .I64 x (by
    simp only [IScalar.min_IScalarTy_I64_eq, IScalar.max_IScalarTy_I64_eq, I64.min_eq, I64.max_eq]
    scalar_tac) as ⟨y, hy⟩
  rw [hcast_u64, hy]

attribute [local step] s32_spec u64_of_i32_spec

theorem s32_bounds (a : U64) : -2 ^ 31 ≤ Num.signed 4 (a.val % 2 ^ 32) ∧ Num.signed 4 (a.val % 2 ^ 32) < 2 ^ 31 := by
  rw [s32_eq, Int.bmod_def]; split <;> omega

theorem i32_eq_iff (x y : I32) : x = y ↔ x.val = y.val := by
  constructor
  · intro h; rw [h]
  · intro h; scalar_tac

theorem i32_min_val : core.num.I32.MIN.val = -2 ^ 31 := rfl

theorem shar_r_32_spec (a b d : U64) :
    alu.shar_r_32 a b ⦃ r => r.val = Exec.threeRegAlu .sharR32 a.val b.val d.val ⦄ := by
  unfold alu.shar_r_32; rw [row_sharR32, floorShift_eq]
  step*

theorem div_s_32_spec (a b d : U64) :
    alu.div_s_32 a b ⦃ r => r.val = Exec.threeRegAlu .divS32 a.val b.val d.val ⦄ := by
  unfold alu.div_s_32; rw [row_divS32, divRtz_eq]
  step with s32_spec as ⟨x, hx⟩
  step with s32_spec as ⟨y, hy⟩
  split
  · rename_i h; rw [i32_eq_iff] at h
    have : Num.signed 4 (b.val % 2 ^ 32) = 0 := by rw [← hy, h]; rfl
    simp only [WP.spec_ok, max_val, this, ite_true]
  · rename_i h; rw [i32_eq_iff] at h
    have hb0 : Num.signed 4 (b.val % 2 ^ 32) ≠ 0 := by rw [← hy]; simpa using h
    simp only [hb0, ite_false]
    have hdiv : ¬ (Num.signed 4 (a.val % 2 ^ 32) = -2 ^ 31 ∧ Num.signed 4 (b.val % 2 ^ 32) = -1) →
        (do let z ← x / y; alu.u64_of_i32 z : Result U64) ⦃ r =>
          r.val = Exec.u64 ((Num.signed 4 (a.val % 2 ^ 32)).tdiv (Num.signed 4 (b.val % 2 ^ 32))) ⦄ := by
      intro hov
      have hy0 : y.val ≠ 0 := by rw [hy]; exact hb0
      have hno : ¬ (x.val = IScalar.min .I32 ∧ y.val = -1) := by
        rw [hx, hy, IScalar.min_IScalarTy_I32_eq, I32.min_eq]
        intro ⟨h1, h2⟩; exact hov ⟨by rw [h1]; norm_num, h2⟩
      obtain ⟨z, hz1, hz2⟩ := IScalar.div_spec hy0 hno
      rw [hz1]
      step with u64_of_i32_spec as ⟨r, hr⟩
      rw [hr, hz2, hx, hy]
    split
    · rename_i h1
      rw [i32_eq_iff, i32_min_val, hx] at h1
      split
      · rename_i h2
        rw [i32_eq_iff, hy] at h2
        rw [if_pos (And.intro h1 (by rw [h2]; rfl))]
        step with u64_of_i32_spec as ⟨r, hr⟩
        rw [hr, hx, h1]
      · rename_i h2
        rw [i32_eq_iff, hy] at h2
        have hov : ¬ (Num.signed 4 (a.val % 2 ^ 32) = -2 ^ 31 ∧ Num.signed 4 (b.val % 2 ^ 32) = -1) := by
          intro ⟨_, h⟩; exact h2 (by rw [h]; rfl)
        rw [if_neg hov]; exact hdiv hov
    · rename_i h1
      rw [i32_eq_iff, i32_min_val, hx] at h1
      have hov : ¬ (Num.signed 4 (a.val % 2 ^ 32) = -2 ^ 31 ∧ Num.signed 4 (b.val % 2 ^ 32) = -1) := by
        intro ⟨h, _⟩; exact h1 h
      rw [if_neg hov]; exact hdiv hov

theorem rem_s_32_spec (a b d : U64) :
    alu.rem_s_32 a b ⦃ r => r.val = Exec.threeRegAlu .remS32 a.val b.val d.val ⦄ := by
  unfold alu.rem_s_32; rw [row_remS32]
  step with s32_spec as ⟨x, hx⟩
  step with s32_spec as ⟨y, hy⟩
  have hrest : ¬ (Num.signed 4 (a.val % 2 ^ 32) = -2 ^ 31 ∧ Num.signed 4 (b.val % 2 ^ 32) = -1) →
      (if y = 0#i32 then alu.u64_of_i32 x else do let z ← x % y; alu.u64_of_i32 z : Result U64) ⦃ r =>
        r.val = Exec.u64 (Num.smod (Num.signed 4 (a.val % 2 ^ 32)) (Num.signed 4 (b.val % 2 ^ 32))) ⦄ := by
    intro _
    split
    · rename_i h; rw [i32_eq_iff] at h
      have : Num.signed 4 (b.val % 2 ^ 32) = 0 := by rw [← hy, h]; rfl
      step with u64_of_i32_spec as ⟨r, hr⟩
      rw [hr, hx, this]; simp [Num.smod]
    · rename_i h; rw [i32_eq_iff] at h
      have hy0 : y.val ≠ 0 := by simpa using h
      step with IScalar.rem_spec x hy0 as ⟨z, hz⟩
      step with u64_of_i32_spec as ⟨r, hr⟩
      rw [hr, hz, hx, hy, smod_eq _ _ (by rw [← hy]; exact hy0)]
  split
  · rename_i h1
    rw [i32_eq_iff, i32_min_val, hx] at h1
    split
    · rename_i h2
      rw [i32_eq_iff, hy] at h2
      rw [if_pos (And.intro h1 (by rw [h2]; rfl))]; simp
    · rename_i h2
      rw [i32_eq_iff, hy] at h2
      have hov : ¬ (Num.signed 4 (a.val % 2 ^ 32) = -2 ^ 31 ∧ Num.signed 4 (b.val % 2 ^ 32) = -1) := by
        intro ⟨_, h⟩; exact h2 (by rw [h]; rfl)
      rw [if_neg hov]; exact hrest hov
  · rename_i h1
    rw [i32_eq_iff, i32_min_val, hx] at h1
    have hov : ¬ (Num.signed 4 (a.val % 2 ^ 32) = -2 ^ 31 ∧ Num.signed 4 (b.val % 2 ^ 32) = -1) := by
      intro ⟨h, _⟩; exact h1 h
    rw [if_neg hov]; exact hrest hov

/-! ## The whole table -/

/-- §A.5.13: `three_reg_alu op a b d` is `Exec.threeRegAlu op a b d`, for every operation. -/
theorem three_reg_alu_spec (op : instr.ThreeRegOp) (a b d : U64) :
    alu.three_reg_alu op a b d ⦃ r =>
      r.val = Exec.threeRegAlu (Bridge.Pvm.ThreeRegOp.toLean op) a.val b.val d.val ⦄ := by
  cases op
  case Add32 => exact add_32_spec a b d
  case Sub32 => exact sub_32_spec a b d
  case Mul32 => exact mul_32_spec a b d
  case DivU32 => exact div_u_32_spec a b d
  case DivS32 => exact div_s_32_spec a b d
  case RemU32 => exact rem_u_32_spec a b d
  case RemS32 => exact rem_s_32_spec a b d
  case ShloL32 => exact shlo_l_32_spec a b d
  case ShloR32 => exact shlo_r_32_spec a b d
  case SharR32 => exact shar_r_32_spec a b d
  case Add64 => exact add_64_spec a b d
  case Sub64 => exact sub_64_spec a b d
  case Mul64 => exact mul_64_spec a b d
  case DivU64 => exact div_u_64_spec a b d
  case DivS64 => exact div_s_64_spec a b d
  case RemU64 => exact rem_u_64_spec a b d
  case RemS64 => exact rem_s_64_spec a b d
  case ShloL64 => exact shlo_l_64_spec a b d
  case ShloR64 => exact shlo_r_64_spec a b d
  case SharR64 => exact shar_r_64_spec a b d
  case And => exact and_spec a b d
  case Xor => exact xor_spec a b d
  case Or => exact or_spec a b d
  case MulUpperSS => exact mul_upper_s_s_spec a b d
  case MulUpperUU => exact mul_upper_u_u_spec a b d
  case MulUpperSU => exact mul_upper_s_u_spec a b d
  case SetLtU => exact set_lt_u_spec a b d
  case SetLtS => exact set_lt_s_spec a b d
  case CmovIz => exact cmov_iz_spec a b d
  case CmovNz => exact cmov_nz_spec a b d
  case RotL64 => exact rot_l_64_spec a b d
  case RotL32 => exact rot_l_32_spec a b d
  case RotR64 => exact rot_r_64_spec a b d
  case RotR32 => exact rot_r_32_spec a b d
  case AndInv => exact and_inv_spec a b d
  case OrInv => exact or_inv_spec a b d
  case Xnor => exact xnor_spec a b d
  case Max => exact max_spec a b d
  case MaxU => exact max_u_spec a b d
  case Min => exact min_spec a b d
  case MinU => exact min_u_spec a b d

/-! ## §A.5.10: two registers and one immediate -/

theorem add_imm_32_spec (a b x : U64) :
    alu.add_imm_32 a b x ⦃ r => Exec.twoRegImmAlu .addImm32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.add_imm_32
  rw [imm_addImm32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (add_32_spec b x 0#u64)
  intro r hr; simp [hr]

theorem and_imm_spec (a b x : U64) :
    alu.and_imm a b x ⦃ r => Exec.twoRegImmAlu .andImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.and_imm
  rw [imm_andImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (and_spec b x 0#u64)
  intro r hr; simp [hr]

theorem xor_imm_spec (a b x : U64) :
    alu.xor_imm a b x ⦃ r => Exec.twoRegImmAlu .xorImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.xor_imm
  rw [imm_xorImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (xor_spec b x 0#u64)
  intro r hr; simp [hr]

theorem or_imm_spec (a b x : U64) :
    alu.or_imm a b x ⦃ r => Exec.twoRegImmAlu .orImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.or_imm
  rw [imm_orImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (or_spec b x 0#u64)
  intro r hr; simp [hr]

theorem mul_imm_32_spec (a b x : U64) :
    alu.mul_imm_32 a b x ⦃ r => Exec.twoRegImmAlu .mulImm32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.mul_imm_32
  rw [imm_mulImm32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (mul_32_spec b x 0#u64)
  intro r hr; simp [hr]

theorem set_lt_u_imm_spec (a b x : U64) :
    alu.set_lt_u_imm a b x ⦃ r => Exec.twoRegImmAlu .setLtUImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.set_lt_u_imm
  rw [imm_setLtUImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (set_lt_u_spec b x 0#u64)
  intro r hr; simp [hr]

theorem set_lt_s_imm_spec (a b x : U64) :
    alu.set_lt_s_imm a b x ⦃ r => Exec.twoRegImmAlu .setLtSImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.set_lt_s_imm
  rw [imm_setLtSImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (set_lt_s_spec b x 0#u64)
  intro r hr; simp [hr]

theorem shlo_l_imm_32_spec (a b x : U64) :
    alu.shlo_l_imm_32 a b x ⦃ r => Exec.twoRegImmAlu .shloLImm32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_l_imm_32
  rw [imm_shloLImm32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_l_32_spec b x 0#u64)
  intro r hr; simp [hr]

theorem shlo_r_imm_32_spec (a b x : U64) :
    alu.shlo_r_imm_32 a b x ⦃ r => Exec.twoRegImmAlu .shloRImm32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_r_imm_32
  rw [imm_shloRImm32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_r_32_spec b x 0#u64)
  intro r hr; simp [hr]

theorem shar_r_imm_32_spec (a b x : U64) :
    alu.shar_r_imm_32 a b x ⦃ r => Exec.twoRegImmAlu .sharRImm32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shar_r_imm_32
  rw [imm_sharRImm32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shar_r_32_spec b x 0#u64)
  intro r hr; simp [hr]

theorem neg_add_imm_32_spec (a b x : U64) :
    alu.neg_add_imm_32 a b x ⦃ r => Exec.twoRegImmAlu .negAddImm32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.neg_add_imm_32
  rw [imm_negAddImm32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (sub_32_spec x b 0#u64)
  intro r hr; simp [hr]

theorem set_gt_u_imm_spec (a b x : U64) :
    alu.set_gt_u_imm a b x ⦃ r => Exec.twoRegImmAlu .setGtUImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.set_gt_u_imm
  rw [imm_setGtUImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (set_lt_u_spec x b 0#u64)
  intro r hr; simp [hr]

theorem set_gt_s_imm_spec (a b x : U64) :
    alu.set_gt_s_imm a b x ⦃ r => Exec.twoRegImmAlu .setGtSImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.set_gt_s_imm
  rw [imm_setGtSImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (set_lt_s_spec x b 0#u64)
  intro r hr; simp [hr]

theorem shlo_l_imm_alt_32_spec (a b x : U64) :
    alu.shlo_l_imm_alt_32 a b x ⦃ r => Exec.twoRegImmAlu .shloLImmAlt32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_l_imm_alt_32
  rw [imm_shloLImmAlt32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_l_32_spec x b 0#u64)
  intro r hr; simp [hr]

theorem shlo_r_imm_alt_32_spec (a b x : U64) :
    alu.shlo_r_imm_alt_32 a b x ⦃ r => Exec.twoRegImmAlu .shloRImmAlt32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_r_imm_alt_32
  rw [imm_shloRImmAlt32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_r_32_spec x b 0#u64)
  intro r hr; simp [hr]

theorem shar_r_imm_alt_32_spec (a b x : U64) :
    alu.shar_r_imm_alt_32 a b x ⦃ r => Exec.twoRegImmAlu .sharRImmAlt32 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shar_r_imm_alt_32
  rw [imm_sharRImmAlt32 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shar_r_32_spec x b 0#u64)
  intro r hr; simp [hr]

theorem cmov_iz_imm_spec (a b x : U64) :
    alu.cmov_iz_imm a b x ⦃ r => Exec.twoRegImmAlu .cmovIzImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.cmov_iz_imm
  rw [imm_cmovIzImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (cmov_iz_spec x b a)
  intro r hr; simp [hr]

theorem cmov_nz_imm_spec (a b x : U64) :
    alu.cmov_nz_imm a b x ⦃ r => Exec.twoRegImmAlu .cmovNzImm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.cmov_nz_imm
  rw [imm_cmovNzImm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (cmov_nz_spec x b a)
  intro r hr; simp [hr]

theorem add_imm_64_spec (a b x : U64) :
    alu.add_imm_64 a b x ⦃ r => Exec.twoRegImmAlu .addImm64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.add_imm_64
  rw [imm_addImm64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (add_64_spec b x 0#u64)
  intro r hr; simp [hr]

theorem mul_imm_64_spec (a b x : U64) :
    alu.mul_imm_64 a b x ⦃ r => Exec.twoRegImmAlu .mulImm64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.mul_imm_64
  rw [imm_mulImm64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (mul_64_spec b x 0#u64)
  intro r hr; simp [hr]

theorem shlo_l_imm_64_spec (a b x : U64) :
    alu.shlo_l_imm_64 a b x ⦃ r => Exec.twoRegImmAlu .shloLImm64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_l_imm_64
  rw [imm_shloLImm64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_l_64_spec b x 0#u64)
  intro r hr; simp [hr]

theorem shlo_r_imm_64_spec (a b x : U64) :
    alu.shlo_r_imm_64 a b x ⦃ r => Exec.twoRegImmAlu .shloRImm64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_r_imm_64
  rw [imm_shloRImm64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_r_64_spec b x 0#u64)
  intro r hr; simp [hr]

theorem shar_r_imm_64_spec (a b x : U64) :
    alu.shar_r_imm_64 a b x ⦃ r => Exec.twoRegImmAlu .sharRImm64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shar_r_imm_64
  rw [imm_sharRImm64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shar_r_64_spec b x 0#u64)
  intro r hr; simp [hr]

theorem neg_add_imm_64_spec (a b x : U64) :
    alu.neg_add_imm_64 a b x ⦃ r => Exec.twoRegImmAlu .negAddImm64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.neg_add_imm_64
  rw [imm_negAddImm64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (sub_64_spec x b 0#u64)
  intro r hr; simp [hr]

theorem shlo_l_imm_alt_64_spec (a b x : U64) :
    alu.shlo_l_imm_alt_64 a b x ⦃ r => Exec.twoRegImmAlu .shloLImmAlt64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_l_imm_alt_64
  rw [imm_shloLImmAlt64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_l_64_spec x b 0#u64)
  intro r hr; simp [hr]

theorem shlo_r_imm_alt_64_spec (a b x : U64) :
    alu.shlo_r_imm_alt_64 a b x ⦃ r => Exec.twoRegImmAlu .shloRImmAlt64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shlo_r_imm_alt_64
  rw [imm_shloRImmAlt64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shlo_r_64_spec x b 0#u64)
  intro r hr; simp [hr]

theorem shar_r_imm_alt_64_spec (a b x : U64) :
    alu.shar_r_imm_alt_64 a b x ⦃ r => Exec.twoRegImmAlu .sharRImmAlt64 a.val b.val x.val = some r.val ⦄ := by
  unfold alu.shar_r_imm_alt_64
  rw [imm_sharRImmAlt64 _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (shar_r_64_spec x b 0#u64)
  intro r hr; simp [hr]

theorem rot_r_64_imm_spec (a b x : U64) :
    alu.rot_r_64_imm a b x ⦃ r => Exec.twoRegImmAlu .rotR64Imm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.rot_r_64_imm
  rw [imm_rotR64Imm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (rot_r_64_spec b x 0#u64)
  intro r hr; simp [hr]

theorem rot_r_64_imm_alt_spec (a b x : U64) :
    alu.rot_r_64_imm_alt a b x ⦃ r => Exec.twoRegImmAlu .rotR64ImmAlt a.val b.val x.val = some r.val ⦄ := by
  unfold alu.rot_r_64_imm_alt
  rw [imm_rotR64ImmAlt _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (rot_r_64_spec x b 0#u64)
  intro r hr; simp [hr]

theorem rot_r_32_imm_spec (a b x : U64) :
    alu.rot_r_32_imm a b x ⦃ r => Exec.twoRegImmAlu .rotR32Imm a.val b.val x.val = some r.val ⦄ := by
  unfold alu.rot_r_32_imm
  rw [imm_rotR32Imm _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (rot_r_32_spec b x 0#u64)
  intro r hr; simp [hr]

theorem rot_r_32_imm_alt_spec (a b x : U64) :
    alu.rot_r_32_imm_alt a b x ⦃ r => Exec.twoRegImmAlu .rotR32ImmAlt a.val b.val x.val = some r.val ⦄ := by
  unfold alu.rot_r_32_imm_alt
  rw [imm_rotR32ImmAlt _ _ _ (lt64 b) (lt64 x)]
  apply WP.spec_mono (rot_r_32_spec x b 0#u64)
  intro r hr; simp [hr]

/-- §A.5.10: `two_reg_imm_alu op a b x` is `Exec.twoRegImmAlu op a b x`, for every operation: `none`
    exactly on the loads and stores, and otherwise the row's value. -/
theorem two_reg_imm_alu_spec (op : instr.TwoRegImmOp) (a b x : U64) :
    alu.two_reg_imm_alu op a b x ⦃ r =>
      r.map (·.val) = Exec.twoRegImmAlu (Bridge.Pvm.TwoRegImmOp.toLean op) a.val b.val x.val ⦄ := by
  cases op
  case AddImm32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with add_imm_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case AndImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with and_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case XorImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with xor_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case OrImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with or_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case MulImm32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with mul_imm_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SetLtUImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with set_lt_u_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SetLtSImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with set_lt_s_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloLImm32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_l_imm_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloRImm32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_r_imm_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SharRImm32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shar_r_imm_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case NegAddImm32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with neg_add_imm_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SetGtUImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with set_gt_u_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SetGtSImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with set_gt_s_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloLImmAlt32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_l_imm_alt_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloRImmAlt32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_r_imm_alt_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SharRImmAlt32 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shar_r_imm_alt_32_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case CmovIzImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with cmov_iz_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case CmovNzImm =>
    dsimp only [alu.two_reg_imm_alu]
    step with cmov_nz_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case AddImm64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with add_imm_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case MulImm64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with mul_imm_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloLImm64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_l_imm_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloRImm64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_r_imm_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SharRImm64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shar_r_imm_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case NegAddImm64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with neg_add_imm_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloLImmAlt64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_l_imm_alt_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case ShloRImmAlt64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shlo_r_imm_alt_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case SharRImmAlt64 =>
    dsimp only [alu.two_reg_imm_alu]
    step with shar_r_imm_alt_64_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case RotR64Imm =>
    dsimp only [alu.two_reg_imm_alu]
    step with rot_r_64_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case RotR64ImmAlt =>
    dsimp only [alu.two_reg_imm_alu]
    step with rot_r_64_imm_alt_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case RotR32Imm =>
    dsimp only [alu.two_reg_imm_alu]
    step with rot_r_32_imm_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case RotR32ImmAlt =>
    dsimp only [alu.two_reg_imm_alu]
    step with rot_r_32_imm_alt_spec a b x as ⟨r, hr⟩
    simp [Bridge.Pvm.TwoRegImmOp.toLean, hr]
  case StoreIndU8 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_storeIndU8]
  case StoreIndU16 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_storeIndU16]
  case StoreIndU32 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_storeIndU32]
  case StoreIndU64 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_storeIndU64]
  case LoadIndU8 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndU8]
  case LoadIndI8 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndI8]
  case LoadIndU16 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndU16]
  case LoadIndI16 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndI16]
  case LoadIndU32 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndU32]
  case LoadIndI32 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndI32]
  case LoadIndU64 => simp [alu.two_reg_imm_alu, Bridge.Pvm.TwoRegImmOp.toLean, imm_loadIndU64]

/-! ## §A.5.9: two registers -/

/-- `(a >> i) & 1` is bit `i` of `a`. -/
theorem bit_val (a i : U64) (hi : i.val < 64) (r : U64) (hr : r.val = (a.val >>> i.val) &&& 1) :
    r.val = if PVM.Num.bit a.val i.val then 1 else 0 := by
  rw [hr, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, bit_eq]
  have := Nat.mod_lt (a.val / 2 ^ i.val) (show 0 < 2 by decide)
  split <;> simp_all <;> omega

theorem popcount_le (w x : Nat) : PVM.Num.popcount w x ≤ w := by
  induction w with
  | zero => simp [popcount_zero]
  | succ w ih => rw [popcount_succ]; split <;> omega

theorem popcount_loop_spec (w a c i : U64) (hw : w.val ≤ 64) (hi : i.val ≤ w.val)
    (hc : c.val = PVM.Num.popcount i.val a.val) :
    alu.popcount_loop w a c i ⦃ r => r.val = PVM.Num.popcount w.val a.val ⦄ := by
  unfold alu.popcount_loop
  split
  · have hc' := popcount_le i.val a.val
    step as ⟨i1, hi1, hi1'⟩
    step as ⟨i2, hi2, hi2'⟩
    have hb := bit_val a i (by scalar_tac) i2 (by rw [hi2, UScalar.val_and, hi1]; rfl)
    step as ⟨c1, hc1⟩
    step as ⟨i3, hi3⟩
    apply popcount_loop_spec w a c1 i3 hw (by scalar_tac)
    rw [hc1, hi3, popcount_succ, hc, hb]
  · simp only [WP.spec_ok]
    have : i.val = w.val := by scalar_tac
    rw [hc, this]
termination_by w.val - i.val
decreasing_by scalar_decr_tac

theorem popcount_spec (w a : U64) (hw : w.val ≤ 64) :
    alu.popcount w a ⦃ r => r.val = PVM.Num.popcount w.val a.val ⦄ :=
  popcount_loop_spec w a 0#u64 0#u64 hw (by simp) (by simp [popcount_zero])

theorem trailing_zeros_loop_spec (w a n : U64) (hw : w.val ≤ 64) (hn : n.val ≤ w.val)
    (hbefore : ∀ j < n.val, PVM.Num.bit a.val j = false) :
    alu.trailing_zeros_loop w a n ⦃ r => r.val = PVM.Num.trailingZeros w.val a.val ⦄ := by
  unfold alu.trailing_zeros_loop
  split
  · step as ⟨i, hi, hi'⟩
    step as ⟨i1, hi1, hi1'⟩
    have hb := bit_val a n (by scalar_tac) i1 (by rw [hi1, UScalar.val_and, hi]; rfl)
    split
    · have h0 : PVM.Num.bit a.val n.val = false := by
        rename_i h; have : i1.val = 0 := by scalar_tac
        split at hb <;> simp_all
      step as ⟨n1, hn1⟩
      apply trailing_zeros_loop_spec w a n1 hw (by scalar_tac)
      intro j hj
      rcases Nat.lt_or_ge j n.val with h | h
      · exact hbefore j h
      · have : j = n.val := by scalar_tac
        subst this; exact h0
    · have h1 : PVM.Num.bit a.val n.val = true := by
        rename_i h; have : i1.val ≠ 0 := by scalar_tac
        split at hb <;> simp_all
      simp only [WP.spec_ok]
      rw [trailingZeros_eq _ _ n.val hn hbefore (Or.inr h1)]
  · simp only [WP.spec_ok]
    rw [trailingZeros_eq _ _ n.val hn hbefore (Or.inl (by scalar_tac))]
termination_by w.val - n.val
decreasing_by scalar_decr_tac

theorem trailing_zeros_spec (w a : U64) (hw : w.val ≤ 64) :
    alu.trailing_zeros w a ⦃ r => r.val = PVM.Num.trailingZeros w.val a.val ⦄ :=
  trailing_zeros_loop_spec w a 0#u64 hw (by simp) (by simp)

theorem leading_zeros_loop_spec (w a n : U64) (hw : w.val ≤ 64) (hn : n.val ≤ w.val)
    (hbefore : ∀ j < n.val, PVM.Num.bit a.val (w.val - 1 - j) = false) :
    alu.leading_zeros_loop w a n ⦃ r => r.val = PVM.Num.leadingZeros w.val a.val ⦄ := by
  unfold alu.leading_zeros_loop
  split
  · step as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    step as ⟨i2, hi2, hi2'⟩
    step as ⟨i3, hi3, hi3'⟩
    have hk1' : k1.val = w.val - 1 - n.val := by scalar_tac
    have hb := bit_val a k1 (by scalar_tac) i3 (by rw [hi3, UScalar.val_and, hi2]; rfl)
    rw [hk1'] at hb
    split
    · have h0 : PVM.Num.bit a.val (w.val - 1 - n.val) = false := by
        rename_i h; have : i3.val = 0 := by scalar_tac
        split at hb <;> simp_all
      step as ⟨n1, hn1⟩
      apply leading_zeros_loop_spec w a n1 hw (by scalar_tac)
      intro j hj
      rcases Nat.lt_or_ge j n.val with h | h
      · exact hbefore j h
      · have : j = n.val := by scalar_tac
        subst this; exact h0
    · have h1 : PVM.Num.bit a.val (w.val - 1 - n.val) = true := by
        rename_i h; have : i3.val ≠ 0 := by scalar_tac
        split at hb <;> simp_all
      simp only [WP.spec_ok]
      rw [leadingZeros_eq _ _ n.val hn hbefore (Or.inr h1)]
  · simp only [WP.spec_ok]
    rw [leadingZeros_eq _ _ n.val hn hbefore (Or.inl (by scalar_tac))]
termination_by w.val - n.val
decreasing_by scalar_decr_tac

theorem leading_zeros_spec (w a : U64) (hw : w.val ≤ 64) :
    alu.leading_zeros w a ⦃ r => r.val = PVM.Num.leadingZeros w.val a.val ⦄ :=
  leading_zeros_loop_spec w a 0#u64 hw (by simp) (by simp)

theorem move_reg_spec (a : U64) : alu.move_reg a ⦃ r => r.val = Exec.twoRegAlu .moveReg a.val ⦄ := by
  simp [alu.move_reg, row_moveReg]

theorem count_set_bits_64_spec (a : U64) :
    alu.count_set_bits_64 a ⦃ r => r.val = Exec.twoRegAlu .countSetBits64 a.val ⦄ := by
  unfold alu.count_set_bits_64; rw [row_countSetBits64]
  exact popcount_spec 64#u64 a (by simp)

theorem count_set_bits_32_spec (a : U64) :
    alu.count_set_bits_32 a ⦃ r => r.val = Exec.twoRegAlu .countSetBits32 a.val ⦄ := by
  unfold alu.count_set_bits_32; rw [row_countSetBits32, popcount_mod _ _ _ le_rfl]
  exact popcount_spec 32#u64 a (by simp)

theorem leading_zero_bits_64_spec (a : U64) :
    alu.leading_zero_bits_64 a ⦃ r => r.val = Exec.twoRegAlu .leadingZeroBits64 a.val ⦄ := by
  unfold alu.leading_zero_bits_64; rw [row_leadingZeroBits64]
  exact leading_zeros_spec 64#u64 a (by simp)

theorem leading_zero_bits_32_spec (a : U64) :
    alu.leading_zero_bits_32 a ⦃ r => r.val = Exec.twoRegAlu .leadingZeroBits32 a.val ⦄ := by
  unfold alu.leading_zero_bits_32; rw [row_leadingZeroBits32, leadingZeros_mod _ _ _ le_rfl]
  exact leading_zeros_spec 32#u64 a (by simp)

theorem trailing_zero_bits_64_spec (a : U64) :
    alu.trailing_zero_bits_64 a ⦃ r => r.val = Exec.twoRegAlu .trailingZeroBits64 a.val ⦄ := by
  unfold alu.trailing_zero_bits_64; rw [row_trailingZeroBits64]
  exact trailing_zeros_spec 64#u64 a (by simp)

theorem trailing_zero_bits_32_spec (a : U64) :
    alu.trailing_zero_bits_32 a ⦃ r => r.val = Exec.twoRegAlu .trailingZeroBits32 a.val ⦄ := by
  unfold alu.trailing_zero_bits_32; rw [row_trailingZeroBits32, trailingZeros_mod _ _ _ le_rfl]
  exact trailing_zeros_spec 32#u64 a (by simp)

theorem zero_extend_16_spec (a : U64) :
    alu.zero_extend_16 a ⦃ r => r.val = Exec.twoRegAlu .zeroExtend16 a.val ⦄ := by
  unfold alu.zero_extend_16; rw [row_zeroExtend16]
  step*

theorem sign_extend_8_spec (a : U64) :
    alu.sign_extend_8 a ⦃ r => r.val = Exec.twoRegAlu .signExtend8 a.val ⦄ := by
  unfold alu.sign_extend_8; rw [row_signExtend8, s8_eq]
  step*
  rw [hcast_u64, i2_post, IScalar.cast_val_eq, i1_post, UScalar.hcast_val_eq, i_post,
    UScalar.cast_val_eq]
  simp only [show UScalarTy.U8.numBits = 8 from rfl, show IScalarTy.I8.numBits = 8 from rfl,
    show IScalarTy.I64.numBits = 64 from rfl, show min 64 8 = 8 from rfl, Int.bmod_bmod]
  rw [Int.natCast_mod, Int.natCast_pow]
  simp only [Nat.cast_ofNat, Int.bmod_def]
  push_cast
  simp only [Int.emod_emod]

theorem sign_extend_16_spec (a : U64) :
    alu.sign_extend_16 a ⦃ r => r.val = Exec.twoRegAlu .signExtend16 a.val ⦄ := by
  unfold alu.sign_extend_16; rw [row_signExtend16, s16_eq]
  step*
  rw [hcast_u64, i2_post, IScalar.cast_val_eq, i1_post, UScalar.hcast_val_eq, i_post,
    UScalar.cast_val_eq]
  simp only [show UScalarTy.U16.numBits = 16 from rfl, show IScalarTy.I16.numBits = 16 from rfl,
    show IScalarTy.I64.numBits = 64 from rfl, show min 64 16 = 16 from rfl, Int.bmod_bmod]
  rw [Int.natCast_mod, Int.natCast_pow]
  simp only [Nat.cast_ofNat, Int.bmod_def]
  push_cast
  simp only [Int.emod_emod]

theorem reverse_bytes_spec (a : U64) :
    alu.reverse_bytes a ⦃ r => r.val = Exec.twoRegAlu .reverseBytes a.val ⦄ := by
  unfold alu.reverse_bytes; rw [row_reverseBytes, reverseBytes_eq]
  have ha := lt64 a
  step*

/-- §A.5.9: `two_reg_alu op a` is `Exec.twoRegAlu op a`, for every operation. -/
theorem two_reg_alu_spec (op : instr.TwoRegOp) (a : U64) :
    alu.two_reg_alu op a ⦃ r => r.val = Exec.twoRegAlu (Bridge.Pvm.TwoRegOp.toLean op) a.val ⦄ := by
  cases op
  case MoveReg =>
    dsimp only [alu.two_reg_alu]
    exact move_reg_spec a
  case CountSetBits64 =>
    dsimp only [alu.two_reg_alu]
    exact count_set_bits_64_spec a
  case CountSetBits32 =>
    dsimp only [alu.two_reg_alu]
    exact count_set_bits_32_spec a
  case LeadingZeroBits64 =>
    dsimp only [alu.two_reg_alu]
    exact leading_zero_bits_64_spec a
  case LeadingZeroBits32 =>
    dsimp only [alu.two_reg_alu]
    exact leading_zero_bits_32_spec a
  case TrailingZeroBits64 =>
    dsimp only [alu.two_reg_alu]
    exact trailing_zero_bits_64_spec a
  case TrailingZeroBits32 =>
    dsimp only [alu.two_reg_alu]
    exact trailing_zero_bits_32_spec a
  case SignExtend8 =>
    dsimp only [alu.two_reg_alu]
    exact sign_extend_8_spec a
  case SignExtend16 =>
    dsimp only [alu.two_reg_alu]
    exact sign_extend_16_spec a
  case ZeroExtend16 =>
    dsimp only [alu.two_reg_alu]
    exact zero_extend_16_spec a
  case ReverseBytes =>
    dsimp only [alu.two_reg_alu]
    exact reverse_bytes_spec a

end Refines.JamPvmAlu
