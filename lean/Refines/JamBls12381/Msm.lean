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

/-- Rust buckets represent jam-lean's, index by index. -/
def BRepr (V : alloc.vec.Vec g1.Jac) (A : Array JamCrypto.G1.Jac) : Prop :=
  V.val.length = A.size ∧ ∀ j (h : j < A.size) (h' : j < V.val.length), JacRepr V.val[j] A[j]

theorem dbl_loop_spec (c : Usize) (acc : g1.Jac) (s : Usize) (hs : s.val ≤ c.val) (a0 : JamCrypto.G1.Jac)
    (hacc : JacRepr acc ((List.range' 0 s.val).foldl (fun a _ => JamCrypto.G1.dbl a) a0)) :
    g1.msm_loop0_loop0 c acc s ⦃ r => JacRepr r ((List.range' 0 c.val).foldl (fun a _ => JamCrypto.G1.dbl a) a0) ⦄ := by
  unfold g1.msm_loop0_loop0
  split
  · step with dbl_spec hacc as ⟨a1, ha1⟩
    step as ⟨s1, hs1⟩
    apply dbl_loop_spec c a1 s1 (by scalar_tac) a0
    rw [hs1, List.range'_1_concat, List.foldl_append]; simpa using ha1
  · have : s.val = c.val := by scalar_tac
    simp only [WP.spec_ok]; rw [← this]; exact hacc
termination_by c.val - s.val
decreasing_by scalar_decr_tac

theorem init_loop_spec (acc : g1.Jac) (hacc : JacRepr acc JamCrypto.G1.Jac.zero) (nb : Usize)
    (hnb : nb.val ≤ 2 ^ 16) (B : alloc.vec.Vec g1.Jac) (t : Usize) (ht : t.val ≤ nb.val)
    (hB : BRepr B (Array.replicate t.val JamCrypto.G1.Jac.zero)) :
    g1.msm_loop0_loop1 acc nb B t ⦃ r => BRepr r (Array.replicate nb.val JamCrypto.G1.Jac.zero) ⦄ := by
  unfold g1.msm_loop0_loop1
  split
  · have hBl : B.length < Usize.max := by
      have := hB.1; simp at this
      have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
      simp only [alloc.vec.Vec.length]; scalar_tac
    step with alloc.vec.Vec.push_spec B acc hBl as ⟨B1, hB1⟩
    step as ⟨t1, ht1⟩
    apply init_loop_spec acc hacc nb hnb B1 t1 (by scalar_tac)
    refine ⟨by simp [hB1, ht1]; have := hB.1; simp at this; omega, ?_⟩
    intro j hj hj'
    simp only [hB1] at hj' ⊢
    simp only [Array.size_replicate] at hj
    have hl : B.val.length = t.val := by have := hB.1; simpa using this
    rw [Array.getElem_replicate]
    by_cases hjl : j < B.val.length
    · rw [List.getElem_append_left hjl]
      have := hB.2 j (by simp; omega) hjl
      simpa using this
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]; exact hacc
  · have : t.val = nb.val := by scalar_tac
    simp only [WP.spec_ok]; rw [← this]; exact hB
termination_by nb.val - t.val
decreasing_by scalar_decr_tac

theorem usize_max_ge : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac

/-- One step of jam-lean's bucket fill (as in `msmBuckets`). -/
abbrev fillStep (pts : Array JamCrypto.G1.Aff) (ks : Array Nat) (c w : Nat) (B : Array JamCrypto.G1.Jac) (i : Nat) :
    Array JamCrypto.G1.Jac :=
  if (msmDigit ks[i]! (w * c) c != 0) = true
  then B.modify (msmDigit ks[i]! (w * c) c) (fun x => JamCrypto.G1.addMixed x pts[i]!) else B

theorem msmDigit_lt (k lo c : Nat) : msmDigit k lo c < 2 ^ c := by
  unfold msmDigit; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)

theorem fill_size (pts : Array JamCrypto.G1.Aff) (ks : Array Nat) (c w : Nat) (l : List Nat)
    (B : Array JamCrypto.G1.Jac) : (l.foldl (fillStep pts ks c w) B).size = B.size := by
  induction l generalizing B with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; unfold fillStep; split <;> simp

theorem fill_loop_spec (points : Slice g1.Aff) (scalars : Slice (Std.Array U64 4#usize))
    (pts : Array JamCrypto.G1.Aff) (ks : Array Nat)
    (hpl : points.length = pts.size) (hkl : scalars.length = ks.size)
    (hpts : ∀ j (h : j < points.val.length), AffRepr points.val[j] pts[j]!)
    (hks : ∀ j (h : j < scalars.val.length), ks[j]! = limbsVal scalars.val[j].val)
    (n c w : Usize) (hn1 : n.val ≤ points.length) (hn2 : n.val ≤ scalars.length)
    (hc1 : 1 ≤ c.val) (hc : c.val ≤ 16) (hw : w.val * c.val + c.val ≤ 2 ^ 16)
    (B : alloc.vec.Vec g1.Jac) (i : Usize) (hi : i.val ≤ n.val)
    (hB : BRepr B ((List.range' 0 i.val).foldl (fillStep pts ks c.val w.val) (Array.replicate (2 ^ c.val) JamCrypto.G1.Jac.zero))) :
    g1.msm_loop0_loop2 points scalars n c w B i ⦃ r => BRepr r (msmBuckets pts ks n.val c.val w.val) ⦄ := by
  unfold g1.msm_loop0_loop2
  have h32 : (2 : Nat) ^ 32 - 1 ≤ Usize.max := usize_max_ge
  split
  · have hin : i.val < n.val := by scalar_tac
    have hfold : (List.range' 0 (i.val + 1)).foldl (fillStep pts ks c.val w.val) (Array.replicate (2 ^ c.val) JamCrypto.G1.Jac.zero) =
        fillStep pts ks c.val w.val ((List.range' 0 i.val).foldl (fillStep pts ks c.val w.val)
          (Array.replicate (2 ^ c.val) JamCrypto.G1.Jac.zero)) i.val := by
      rw [List.range'_1_concat, List.foldl_append]; simp
    have hAs : ((List.range' 0 i.val).foldl (fillStep pts ks c.val w.val)
        (Array.replicate (2 ^ c.val) JamCrypto.G1.Jac.zero)).size = 2 ^ c.val := by
      rw [fill_size]; simp
    generalize (List.range' 0 i.val).foldl (fillStep pts ks c.val w.val) (Array.replicate (2 ^ c.val) JamCrypto.G1.Jac.zero) = A at hB hfold hAs
    step as ⟨a, ha⟩
    have hka : ks[i.val]! = limbsVal a.val := by rw [hks i.val (by scalar_tac), ha]
    step as ⟨i1, hi1⟩
    step with window_digit_spec a i1 c hc (by scalar_tac) as ⟨d, hd⟩
    rw [hi1, ← hka] at hd
    have hdlt : d.val < 2 ^ c.val := by rw [hd]; exact msmDigit_lt _ _ _
    have hBl : B.val.length = A.size := hB.1
    split
    · rename_i hd0
      have hd0' : d.val ≠ 0 := by
        intro h; simp only [bne_iff_ne, ne_eq] at hd0; exact hd0 (UScalar.eq_of_val_eq (by simpa using h))
      have hdB : d.val < B.val.length := by rw [hBl, hAs]; exact hdlt
      step as ⟨j, hj⟩
      have hjr : JacRepr j A[d.val] := by
        rw [hj]; exact hB.2 d.val (by rw [hAs]; exact hdlt) hdB
      step as ⟨a1, ha1⟩
      have ha1r : AffRepr a1 pts[i.val]! := by
        rw [ha1]; exact hpts i.val (by scalar_tac)
      step with add_mixed_spec hjr ha1r as ⟨j1, hj1⟩
      step as ⟨x, hjj, hback⟩
      obtain ⟨x1, back⟩ := x
      simp only at hback
      step as ⟨i2, hi2⟩
      apply fill_loop_spec points scalars pts ks hpl hkl hpts hks n c w hn1 hn2 hc1 hc hw _ i2 (by scalar_tac)
      rw [hi2, hfold]
      unfold fillStep
      have hc' : (msmDigit ks[i.val]! (w.val * c.val) c.val != 0) = true := by
        rw [← hd]; simpa using hd0'
      rw [hc', ite_eq_left_of_eq_true _ _ (eq_self true), hback]
      refine ⟨by simp [hBl], ?_⟩
      intro k hk hk'
      simp only [Array.size_modify] at hk
      rw [Array.getElem_modify]
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set] at hk' ⊢
      simp only [← hd]
      by_cases hkd : d.val = k
      · subst hkd; simp only [↓reduceIte]; exact hj1
      · simp only [hkd, ↓reduceIte]; exact hB.2 k hk (by simpa using hk')
    · rename_i hd0
      have hd0' : d.val = 0 := by simpa using hd0
      step as ⟨i2, hi2⟩
      apply fill_loop_spec points scalars pts ks hpl hkl hpts hks n c w hn1 hn2 hc1 hc hw B i2 (by scalar_tac)
      rw [hi2, hfold]
      unfold fillStep
      rw [← hd, hd0']
      simpa using hB
  · have : i.val = n.val := by scalar_tac
    simp only [WP.spec_ok]; rw [this] at hB; unfold msmBuckets; exact hB
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

end Refines.JamBls12381
