import Refines.JamBls12381.G1

/-! # G1 multi-scalar multiplication (`g1::msm`) against jam-lean's `G1.msm`

Pippenger's bucket method with jam-lean's window choice. The length bound $n \le 2^{16}$ keeps the
window's cost arithmetic within a `usize` (ring sizes are at most 2048; the SRS has 6145 points). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 Refines.JamCryptoField Spec.Bls12381 Bridge

theorem scalar_bits_val : g1.SCALAR_BITS.val = JamCrypto.G1.scalarBits := by
  unfold g1.SCALAR_BITS; rfl

theorem window_loop_spec (n best bc c : Usize) (hn : n.val ≤ 2 ^ 16) (hc2 : 2 ≤ c.val) (hc : c.val ≤ 17)
    (hs : (best.val, bc.val) = (List.range' 2 (c.val - 2)).foldl (winStep n.val) (1, (JamCrypto.G1.scalarBits + 0) * (n.val + 4))) :
    g1.window_loop n best bc c ⦃ r => r.val = JamCrypto.G1.window n.val ⦄ := by
  unfold g1.window_loop
  have hsb : JamCrypto.G1.scalarBits = 255 := rfl
  split
  · have hc17 : c.val < 17 := by scalar_tac
    have hsv := scalar_bits_val
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    · have : (32 : Nat) ≤ Usize.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
      scalar_tac
    have hi4v : i4.val = 2 ^ (c.val + 1) := by
      rw [hi4, hi3, Nat.shiftLeft_eq, Nat.one_mul]
      apply Nat.mod_eq_of_lt
      have : (2 : Nat) ^ (c.val + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
      simp [Usize.size, Usize.max] at *; omega
    step as ⟨i5, hi5⟩
    · have : (2 : Nat) ^ (c.val + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
      omega
    have hi2b : i2.val ≤ 128 := by
      rw [hi2, hi1, hi, hsv, hsb]; apply Nat.div_le_of_le_mul; omega
    step as ⟨cost, hcost⟩
    · have : (2 : Nat) ^ (c.val + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
      have : i5.val ≤ 2 ^ 16 + 2 ^ 17 := by rw [hi5, hi4v]; omega
      calc i2.val * i5.val ≤ 128 * (2 ^ 16 + 2 ^ 17) := Nat.mul_le_mul hi2b this
        _ ≤ Usize.max := by omega
    have hcv : cost.val = winCost n.val c.val := by
      rw [hcost, hi2, hi5, hi1, hi, hi4v, hsv]; rfl
    have hstep : (List.range' 2 (c.val + 1 - 2)).foldl (winStep n.val) (1, (JamCrypto.G1.scalarBits + 0) * (n.val + 4)) =
        winStep n.val ((List.range' 2 (c.val - 2)).foldl (winStep n.val) (1, (JamCrypto.G1.scalarBits + 0) * (n.val + 4))) c.val := by
      rw [show c.val + 1 - 2 = (c.val - 2) + 1 by omega, List.range'_1_concat, List.foldl_append]
      simp; congr 1; omega
    split
    · rename_i h
      have hlt : winCost n.val c.val < (best.val, bc.val).2 := by
        show winCost n.val c.val < bc.val; rw [← hcv]; scalar_tac
      simp only [Std.bind_ok]
      apply window_loop_spec n c cost i3 hn (by scalar_tac) (by scalar_tac)
      rw [hi3, hstep, ← hs]; unfold winStep
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hcv]
    · rename_i h
      have hlt : ¬ winCost n.val c.val < (best.val, bc.val).2 := by
        show ¬ winCost n.val c.val < bc.val; rw [← hcv]; scalar_tac
      simp only [Std.bind_ok]
      apply window_loop_spec n best bc i3 hn (by scalar_tac) (by scalar_tac)
      rw [hi3, hstep, ← hs]; unfold winStep
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
  · have : c.val = 17 := by scalar_tac
    simp only [WP.spec_ok]
    rw [window_eq, ← show c.val - 2 = 15 by omega]
    exact congrArg Prod.fst hs
termination_by 17 - c.val
decreasing_by all_goals scalar_decr_tac

/-- jam-lean's window width for $n \le 2^{16}$ points. -/
@[step] theorem window_spec (n : Usize) (hn : n.val ≤ 2 ^ 16) :
    g1.window n ⦃ c => c.val = JamCrypto.G1.window n.val ⦄ := by
  unfold g1.window
  have hsv := scalar_bits_val
  have hsb : JamCrypto.G1.scalarBits = 255 := rfl
  step as ⟨i, hi⟩
  step as ⟨bc, hbc⟩
  apply window_loop_spec n 1#usize bc 2#usize hn (by simp) (by simp)
  rw [hbc, hi, hsv]; rfl

theorem shift_mod_succ (K lo b : Nat) :
    (K >>> lo) % 2 ^ (b + 1) = (K >>> lo) % 2 ^ b + 2 ^ b * ((K >>> (lo + b)) % 2) := by
  rw [Nat.mod_pow_succ, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]

theorem window_digit_loop_spec (k : Std.Array U64 4#usize) (lo c d b : Usize) (hc : c.val ≤ 16)
    (hlo : lo.val + c.val ≤ Usize.max) (hb : b.val ≤ c.val)
    (hd : d.val = (limbsVal k.val >>> lo.val) % 2 ^ b.val) :
    g1.window_digit_loop k lo c d b ⦃ r => r.val = msmDigit (limbsVal k.val) lo.val c.val ⦄ := by
  unfold g1.window_digit_loop
  have hK : limbsVal k.val < 2 ^ 256 := by have := limbsVal_lt k.val; simpa using this
  split
  · have hbc : b.val < c.val := by scalar_tac
    step as ⟨i, hi⟩
    have hsucc := shift_mod_succ (limbsVal k.val) lo.val b.val
    have hdlt : d.val < 2 ^ b.val := by rw [hd]; exact Nat.mod_lt _ (by positivity)
    have hb16 : (2 : Nat) ^ b.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h32 : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
    split
    · step with bit_n_spec k i (by scalar_tac) as ⟨bit, hbit⟩
      split
      · rename_i h1
        step as ⟨i2, hi2⟩
        · have : (32 : Nat) ≤ Usize.numBits := by
            rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
          scalar_tac
        have hsz : (2 : Nat) ^ 32 ≤ Usize.size := by
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
        have hi2v : i2.val = 2 ^ b.val := by
          rw [hi2, Nat.shiftLeft_eq, Nat.one_mul]; apply Nat.mod_eq_of_lt; omega
        step as ⟨d1, hd1⟩
        step as ⟨b1, hb1⟩
        apply window_digit_loop_spec k lo c d1 b1 hc hlo (by scalar_tac)
        have hbit1 : (limbsVal k.val >>> (lo.val + b.val)) % 2 = 1 := by
          rw [show lo.val + b.val = i.val from hi.symm, Nat.shiftRight_eq_div_pow, ← hbit, h1]; rfl
        rw [hb1, hsucc, hd1, hd, hi2v, hbit1]; ring
      · rename_i h1
        step as ⟨b1, hb1⟩
        apply window_digit_loop_spec k lo c d b1 hc hlo (by scalar_tac)
        rw [hb1, hsucc, hd]
        have hb0 : bit.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
        have hbit0 : (limbsVal k.val >>> (lo.val + b.val)) % 2 = 0 := by
          rw [show lo.val + b.val = i.val from hi.symm, Nat.shiftRight_eq_div_pow, ← hbit]
          have : bit.val ≤ 1 := by rw [hbit]; omega
          omega
        rw [hbit0]; ring
    · rename_i h1
      step as ⟨b1, hb1⟩
      apply window_digit_loop_spec k lo c d b1 hc hlo (by scalar_tac)
      rw [hb1, hsucc, hd]
      have hi256 : 256 ≤ lo.val + b.val := by rw [← hi]; scalar_tac
      have : (limbsVal k.val >>> (lo.val + b.val)) % 2 = 0 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
        calc limbsVal k.val < 2 ^ 256 := hK
          _ ≤ 2 ^ (lo.val + b.val) := Nat.pow_le_pow_right (by norm_num) hi256
      rw [this]; ring
  · have : b.val = c.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [hd, this, msmDigit, Nat.and_two_pow_sub_one_eq_mod]
termination_by c.val - b.val
decreasing_by all_goals scalar_decr_tac

/-- The `c`-bit digit of the scalar at bit `lo`, as jam-lean's `(k >>> lo) &&& (2^c - 1)`. -/
theorem window_digit_spec (k : Std.Array U64 4#usize) (lo c : Usize) (hc : c.val ≤ 16)
    (hlo : lo.val + c.val ≤ Usize.max) :
    g1.window_digit k lo c ⦃ r => r.val = msmDigit (limbsVal k.val) lo.val c.val ⦄ := by
  unfold g1.window_digit
  exact window_digit_loop_spec k lo c 0#usize 0#usize hc hlo (by simp) (by simp [Nat.mod_one])

end Refines.JamBls12381
