import Refines.JamCryptoField.Mont
import Refines.JamCryptoField.Divide
import Spec.Bls12381

/-! # The extended Euclidean inverse (`mont.inv_euclid`)

The Rust runs jam-lean's `Field.invMod` step for step: the same fuel ($2 \lfloor \log_2 p \rfloor + 4$),
the same Euclidean steps on the remainders (plain integers, by `divmod_n`), and the Bezout
coefficients kept mod $p$ as elements. So it returns `Field.invMod x p` for every element $x$,
with no assumption that $p$ is prime and no termination argument. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge Spec.Bls12381

/-- The coefficient update $s_0 - q s_1$, mod $p$, as the Rust computes it on residues. -/
theorem coef_step (p q : Nat) (S0 S1 : Int) (hp : 0 < p) :
    ((S0 % p).toNat + p - (q % p * (S1 % p).toNat % p)) % p = ((S0 - q * S1) % p).toNat := by
  have h0 : 0 ≤ S0 % (p : Int) := Int.emod_nonneg _ (by omega)
  have h1 : 0 ≤ S1 % (p : Int) := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ (S0 - q * S1) % (p : Int) := Int.emod_nonneg _ (by omega)
  have hlt : q % p * (S1 % p).toNat % p ≤ p := (Nat.mod_lt _ hp).le
  apply @Nat.cast_injective ℤ
  simp only [Int.toNat_of_nonneg h2]
  push_cast [Nat.cast_sub (show q % p * (S1 % p).toNat % p ≤ (S0 % p).toNat + p by omega)]
  rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
  apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
  push_cast [ZMod.intCast_mod, ZMod.natCast_self]
  ring

/-- The Rust loop state represents jam-lean's $(r_0, r_1, s_0, s_1)$: the remainders as plain
    integers (at most $p$), the coefficients as elements of their residues. -/
def EState {N : Usize} (p : Nat) (R0 R1 S0 S1 : Std.Array U64 N) (st : Nat × Nat × Int × Int) : Prop :=
  limbsVal R0.val = st.1 ∧ limbsVal R1.val = st.2.1 ∧ st.1 ≤ p ∧ st.2.1 ≤ p ∧
  Repr p S0 ((st.2.2.1 % p).toNat) ∧ Repr p S1 ((st.2.2.2 % p).toNat)

theorem inv_euclid_loop_spec {N : Usize} (mp : Std.Array U64 N) (ni : U64) (mr1 mr2 : Std.Array U64 N)
    {p : Nat} (h : ModOk ⟨mp, ni, mr1, mr2⟩ p) (hN : 64 * N.val ≤ Usize.max)
    (fuel k : Usize) (hk : k.val ≤ fuel.val)
    (R0 R1 S0 S1 : Std.Array U64 N) (st : Nat × Nat × Int × Int) (hs : EState p R0 R1 S0 S1 st) :
    mont.inv_euclid_loop mp ni mr1 mr2 fuel R0 R1 S0 S1 k ⦃ c =>
      Repr p c (((eStep^[fuel.val - k.val] st).2.2.1 % p).toNat) ⦄ := by
  obtain ⟨hr0, hr1, hb0, hb1, hs0, hs1⟩ := hs
  have hp := h.pos
  have hmp : limbsVal mp.val = p := h.hp
  unfold mont.inv_euclid_loop
  split
  · have hkf : k.val < fuel.val := by scalar_tac
    have hit : fuel.val - k.val = (fuel.val - (k.val + 1)) + 1 := by omega
    step with is_zero_n_spec R1 as ⟨z, hz⟩
    by_cases hz0 : st.2.1 = 0
    · -- r1 = 0: the step leaves the state
      have hzt : z = true := by rw [hz, hr1, hz0]; rfl
      simp only [hzt, ↓reduceIte]
      step as ⟨k1, hk1⟩
      have hst : eStep st = st := by unfold eStep; simp [hz0]
      rw [hit, Function.iterate_succ_apply, hst]
      have := inv_euclid_loop_spec mp ni mr1 mr2 h hN fuel k1 (by scalar_tac) R0 R1 S0 S1 st
        ⟨hr0, hr1, hb0, hb1, hs0, hs1⟩
      rw [hk1] at this; exact this
    · have hzf : z = false := by rw [hz, hr1]; simp [hz0]
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      have hR1pos : 0 < limbsVal R1.val := by rw [hr1]; omega
      have hR1b : 2 * limbsVal R1.val ≤ 2 ^ (64 * N.val) := by have := h.hp2; rw [hr1]; omega
      step with divmod_n_spec R0 R1 hN hR1pos hR1b as ⟨qr2, hq, hr2⟩
      obtain ⟨q, r2⟩ := qr2
      rw [hr0, hr1] at hq hr2
      have hqle : st.1 / st.2.1 ≤ p := le_trans (Nat.div_le_self _ _) hb0
      step as ⟨lt, hlt⟩
      -- q reduced once: q mod p
      have hif : (if lt then ok q else do let (qr1, _) ← limbs.sub_n q mp; ok qr1) ⦃ qr =>
          limbsVal qr.val = st.1 / st.2.1 % p ⦄ := by
        by_cases hl : st.1 / st.2.1 < p
        · have : lt = true := by rw [hlt, hq, hmp]; simp [hl]
          simp only [this, ↓reduceIte, WP.spec_ok]
          rw [hq, Nat.mod_eq_of_lt hl]
        · have hlf : lt = false := by rw [hlt, hq, hmp]; simp [hl]
          have hqp : st.1 / st.2.1 = p := by omega
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          step with sub_n_spec q mp as ⟨d, w, hw, _hw1⟩
          rw [hq, hmp, hqp] at hw
          have := limbsVal_lt d.val; simp at this
          rw [hqp, Nat.mod_self]
          rcases Nat.eq_zero_or_pos w.val with hw0 | hw0
          · rw [hw0] at hw; omega
          · exfalso
            have : 2 ^ (64 * N.val) ≤ 2 ^ (64 * N.val) * w.val := Nat.le_mul_of_pos_right _ hw0
            omega
      step with hif as ⟨qr, hqr⟩
      step with from_int_spec h qr (by rw [hqr]; exact Nat.mod_lt _ hp) as ⟨qe, hqe⟩
      step with mul_spec h hqe hs1 as ⟨t, ht⟩
      step with sub_spec h hs0 ht as ⟨s2, hs2⟩
      step as ⟨k1, hk1⟩
      rw [hqr, coef_step p (st.1 / st.2.1) _ _ hp] at hs2
      have hst : eStep st = (st.2.1, st.1 % st.2.1, st.2.2.2,
          st.2.2.1 - ((st.1 / st.2.1 : Nat) : Int) * st.2.2.2) := by
        unfold eStep
        simp only [bne_iff_ne, ne_eq, hz0, not_false_eq_true, ↓reduceIte]
        congr 2
        rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
      rw [hit, Function.iterate_succ_apply, hst]
      have := inv_euclid_loop_spec mp ni mr1 mr2 h hN fuel k1 (by scalar_tac) R1 r2 S1 s2
        (st.2.1, st.1 % st.2.1, st.2.2.2, st.2.2.1 - ((st.1 / st.2.1 : Nat) : Int) * st.2.2.2)
        ⟨hr1, hr2, hb1, le_trans (Nat.mod_lt _ (by omega)).le hb1, hs1, hs2⟩
      rw [hk1] at this; exact this
  · have : fuel.val - k.val = 0 := by scalar_tac
    rw [this, Function.iterate_zero_apply]
    simp only [WP.spec_ok]
    exact hs0
termination_by fuel.val - k.val
decreasing_by all_goals scalar_decr_tac

/-- **The extended Euclidean inverse**: `inv_euclid` returns jam-lean's `Field.invMod x p` (0 for
    0), for any modulus satisfying `ModOk` (no primality assumption). -/
theorem inv_euclid_spec {N : Usize} {m : mont.Modulus N} {p : Nat} (h : ModOk m p) (hp1 : 1 < p)
    (hN : 2 * (64 * N.val) + 4 ≤ Usize.max) {a : Std.Array U64 N} {x : Nat} (ha : Repr p a x) :
    mont.inv_euclid m a ⦃ c => Repr p c (JamCrypto.Field.invMod x p) ⦄ := by
  obtain ⟨mp, ni, mr1, mr2⟩ := m
  unfold mont.inv_euclid
  step with to_int_spec h ha hp1 as ⟨xi, hxi⟩
  step with is_zero_n_spec xi as ⟨z, hz⟩
  rw [invMod_eq, Nat.mod_eq_of_lt ha.2]
  by_cases hx0 : x = 0
  · have : z = true := by rw [hz, hxi, hx0]; rfl
    simp only [this, ↓reduceIte, hx0, beq_self_eq_true, WP.spec_ok]
    exact repr_zero (by omega)
  · have hzf : z = false := by rw [hz, hxi]; simp [hx0]
    have hxb : (x == 0) = false := by simp [hx0]
    simp only [hzf, Bool.false_eq_true, ↓reduceIte, hxb]
    step with log2_n_spec mp (by omega) as ⟨l, hl⟩
    have hmp0 : limbsVal mp.val = p := h.hp
    have hlb : l.val < 64 * N.val := by
      rw [hl, hmp0]
      exact (Nat.log2_lt (by omega)).mpr (by have := h.hp2; omega)
    step as ⟨l2, hl2⟩
    step as ⟨fuel, hfuel⟩
    have hmp : limbsVal mp.val = p := h.hp
    have := inv_euclid_loop_spec mp ni mr1 mr2 h (by omega) fuel 0#usize (by simp)
      mp xi (Std.Array.repeat N 0#u64) mr1 (p, x, 0, 1)
      ⟨hmp, hxi, le_refl _, ha.2.le, by simpa using repr_zero (N := N) (by omega),
        by simpa [Int.emod_eq_of_lt (show (0 : Int) ≤ 1 by omega) (show (1 : Int) < p by omega)]
          using repr_one h hp1⟩
    rw [show fuel.val - (0#usize).val = 2 * p.log2 + 4 by rw [hfuel, hl2, hl, hmp]; simp] at this
    exact this

end Refines.JamCryptoField
