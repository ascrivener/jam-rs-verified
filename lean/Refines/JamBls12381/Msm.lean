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

/-- One step of jam-lean's running sums (as in `msmSum`). -/
abbrev sumStep (nb : Nat) (B : Array JamCrypto.G1.Jac) (s : JamCrypto.G1.Jac × JamCrypto.G1.Jac) (k : Nat) :
    JamCrypto.G1.Jac × JamCrypto.G1.Jac :=
  (JamCrypto.G1.addJ s.1 B[nb - 1 - k]!, JamCrypto.G1.addJ s.2 (JamCrypto.G1.addJ s.1 B[nb - 1 - k]!))

theorem sum_loop_spec (nb : Usize) (hnb : 1 ≤ nb.val) (V : alloc.vec.Vec g1.Jac) (A : Array JamCrypto.G1.Jac)
    (hV : BRepr V A) (hA : A.size = nb.val) (R S : g1.Jac) (k : Usize) (hk : k.val ≤ nb.val - 1)
    (hRS : JacRepr R ((List.range' 0 k.val).foldl (sumStep nb.val A) (JamCrypto.G1.Jac.zero, JamCrypto.G1.Jac.zero)).1 ∧
      JacRepr S ((List.range' 0 k.val).foldl (sumStep nb.val A) (JamCrypto.G1.Jac.zero, JamCrypto.G1.Jac.zero)).2) :
    g1.msm_loop0_loop3 nb V R S k ⦃ r =>
      JacRepr r ((List.range' 0 (nb.val - 1)).foldl (sumStep nb.val A) (JamCrypto.G1.Jac.zero, JamCrypto.G1.Jac.zero)).2 ⦄ := by
  unfold g1.msm_loop0_loop3
  step as ⟨i, hi⟩
  split
  · have hki : k.val < nb.val - 1 := by scalar_tac
    have hfold : (List.range' 0 (k.val + 1)).foldl (sumStep nb.val A) (JamCrypto.G1.Jac.zero, JamCrypto.G1.Jac.zero) =
        sumStep nb.val A ((List.range' 0 k.val).foldl (sumStep nb.val A) (JamCrypto.G1.Jac.zero, JamCrypto.G1.Jac.zero)) k.val := by
      rw [List.range'_1_concat, List.foldl_append]; simp
    generalize (List.range' 0 k.val).foldl (sumStep nb.val A) (JamCrypto.G1.Jac.zero, JamCrypto.G1.Jac.zero) = T at hRS hfold
    step as ⟨d, hd⟩
    have hdA : d.val < A.size := by rw [hA]; scalar_tac
    have hdV : d.val < V.val.length := by rw [hV.1]; exact hdA
    step as ⟨j, hj⟩
    have hjr : JacRepr j A[nb.val - 1 - k.val]! := by
      rw [hj, show nb.val - 1 - k.val = d.val by scalar_tac, getElem!_pos A d.val hdA]
      exact hV.2 d.val hdA hdV
    step with add_j_spec hRS.1 hjr as ⟨r1, hr1⟩
    step with add_j_spec hRS.2 hr1 as ⟨s1, hs1⟩
    step as ⟨k1, hk1⟩
    apply sum_loop_spec nb hnb V A hV hA r1 s1 k1 (by scalar_tac)
    rw [hk1, hfold]
    exact ⟨hr1, hs1⟩
  · have : k.val = nb.val - 1 := by scalar_tac
    simp only [WP.spec_ok]; rw [← this]; exact hRS.2
termination_by nb.val - k.val
decreasing_by scalar_decr_tac

theorem window_bounds (n : Nat) : 1 ≤ JamCrypto.G1.window n ∧ JamCrypto.G1.window n ≤ 16 := by
  rw [window_eq]
  have key : ∀ (l : List Nat) (s : Nat × Nat), (∀ c ∈ l, 2 ≤ c ∧ c ≤ 16) → 1 ≤ s.1 → s.1 ≤ 16 →
      1 ≤ (l.foldl (winStep n) s).1 ∧ (l.foldl (winStep n) s).1 ≤ 16 := by
    intro l
    induction l with
    | nil => intro s _ h1 h2; exact ⟨h1, h2⟩
    | cons x l ih =>
      intro s hl h1 h2
      rw [List.foldl_cons]
      have hx := hl x (by simp)
      apply ih _ (fun c hc => hl c (by simp [hc]))
      · unfold winStep; split <;> simp <;> omega
      · unfold winStep; split <;> simp <;> omega
  apply key _ _ _ (by simp) (by simp)
  intro c hc; simp [List.mem_range'] at hc; omega

/-- jam-lean's window step of `msm` (as in `msm_eq`). -/
abbrev winFold (pts : Array JamCrypto.G1.Aff) (ks : Array Nat) (n c nw wi : Nat) : JamCrypto.G1.Jac :=
  (List.range' 0 wi).foldl (msmWin pts ks n c nw) JamCrypto.G1.Jac.zero

theorem outer_loop_spec (acc : g1.Jac) (hacc : JacRepr acc JamCrypto.G1.Jac.zero)
    (points : Slice g1.Aff) (scalars : Slice (Std.Array U64 4#usize))
    (pts : Array JamCrypto.G1.Aff) (ks : Array Nat)
    (hpl : points.length = pts.size) (hkl : scalars.length = ks.size)
    (hpts : ∀ j (h : j < points.val.length), AffRepr points.val[j] pts[j]!)
    (hks : ∀ j (h : j < scalars.val.length), ks[j]! = limbsVal scalars.val[j].val)
    (n c nw nb : Usize) (hn1 : n.val ≤ points.length) (hn2 : n.val ≤ scalars.length)
    (hc1 : 1 ≤ c.val) (hc : c.val ≤ 16) (hnw : nw.val * c.val ≤ 2 ^ 16) (hnb : nb.val = 2 ^ c.val)
    (A : g1.Jac) (wi : Usize) (hwi : wi.val ≤ nw.val)
    (hA : JacRepr A (winFold pts ks n.val c.val nw.val wi.val)) :
    g1.msm_loop0 acc points scalars n c nw nb A wi ⦃ r =>
      JacRepr r (winFold pts ks n.val c.val nw.val nw.val) ⦄ := by
  unfold g1.msm_loop0
  have h32 : (2 : Nat) ^ 32 - 1 ≤ Usize.max := usize_max_ge
  have hnb16 : nb.val ≤ 2 ^ 16 := by rw [hnb]; exact Nat.pow_le_pow_right (by norm_num) hc
  split
  · have hwin : wi.val < nw.val := by scalar_tac
    have hfold : winFold pts ks n.val c.val nw.val (wi.val + 1) =
        msmWin pts ks n.val c.val nw.val (winFold pts ks n.val c.val nw.val wi.val) wi.val := by
      simp only [winFold]; rw [List.range'_1_concat, List.foldl_append]; simp
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    have hwv : w.val = nw.val - 1 - wi.val := by rw [hw, hi]
    step with dbl_loop_spec c A 0#usize (by simp) _ (by simpa using hA) as ⟨acc2, hacc2⟩
    step with init_loop_spec acc hacc nb hnb16 (alloc.vec.Vec.new g1.Jac) 0#usize (by simp)
      ⟨by simp, fun j hj => by simp at hj⟩ as ⟨B, hB⟩
    have hwc : w.val * c.val + c.val ≤ 2 ^ 16 := by
      have : w.val + 1 ≤ nw.val := by omega
      calc w.val * c.val + c.val = (w.val + 1) * c.val := by ring
        _ ≤ nw.val * c.val := Nat.mul_le_mul_right _ this
        _ ≤ 2 ^ 16 := hnw
    step with fill_loop_spec points scalars pts ks hpl hkl hpts hks n c w hn1 hn2 hc1 hc hwc B 0#usize (by simp)
      (by simpa [hnb] using hB) as ⟨B1, hB1⟩
    have hB1s : (msmBuckets pts ks n.val c.val w.val).size = nb.val := by
      unfold msmBuckets; rw [fill_size]; simp [hnb]
    step with sum_loop_spec nb (by rw [hnb]; exact Nat.one_le_two_pow) B1 _ hB1 hB1s acc acc 0#usize (by simp)
      (by simpa using And.intro hacc hacc) as ⟨sm, hsm⟩
    step with add_j_spec hacc2 hsm as ⟨acc3, hacc3⟩
    step as ⟨wi1, hwi1⟩
    apply outer_loop_spec acc hacc points scalars pts ks hpl hkl hpts hks n c nw nb hn1 hn2 hc1 hc hnw hnb
      acc3 wi1 (by scalar_tac)
    rw [hwi1, hfold]
    unfold msmWin msmSum
    rw [← hwv, ← hnb]
    exact hacc3
  · have : wi.val = nw.val := by scalar_tac
    simp only [WP.spec_ok]; rw [this] at hA; exact hA
termination_by nw.val - wi.val
decreasing_by scalar_decr_tac

/-- **Multi-scalar multiplication**: `g1::msm` returns jam-lean's `G1.msm pts ks` for points and
    scalars related elementwise, using at most $2^{16}$ of them (`min` of the two lengths: the
    Rust and jam-lean both use only the first $\min(|pts|, |ks|)$ pairs). -/
theorem msm_spec (points : Slice g1.Aff) (scalars : Slice (Std.Array U64 4#usize))
    (pts : Array JamCrypto.G1.Aff) (ks : Array Nat)
    (hpts : List.Forall₂ AffRepr points.val pts.toList)
    (hks : scalars.val.map (fun s => limbsVal s.val) = ks.toList)
    (hlen : min points.length scalars.length ≤ 2 ^ 16) :
    g1.msm points scalars ⦃ r => JacRepr r (JamCrypto.G1.msm pts ks) ⦄ := by
  have hpl : points.length = pts.size := by
    show points.val.length = _; rw [hpts.length_eq, Array.length_toList]
  have hkl : scalars.length = ks.size := by
    show scalars.val.length = _
    rw [← List.length_map (f := fun s => limbsVal s.val), hks, Array.length_toList]
  have hpts' : ∀ j (h : j < points.val.length), AffRepr points.val[j] pts[j]! := by
    intro j h
    have hj : j < pts.size := by rw [← hpl]; exact h
    rw [getElem!_pos pts j hj]
    have := hpts.get h (by rw [← hpts.length_eq]; exact h)
    simpa using this
  have hks' : ∀ j (h : j < scalars.val.length), ks[j]! = limbsVal scalars.val[j].val := by
    intro j h
    have hj : j < ks.size := by rw [← hkl]; exact h
    rw [getElem!_pos ks j hj]
    have := congrArg (fun l => l[j]?) hks
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
      Array.getElem?_toList, Array.getElem?_eq_getElem hj] at this
    exact (Option.some.inj this).symm
  clear hpts hks
  unfold g1.msm
  rw [msm_eq, ← hpl, ← hkl]
  have h32 : (2 : Nat) ^ 32 - 1 ≤ Usize.max := usize_max_ge
  obtain ⟨n, hN, hn⟩ : ∃ n : Usize, (if points.len < scalars.len then ok points.len else ok scalars.len) = ok n ∧
      n.val = min points.length scalars.length := by
    split
    · rename_i h; exact ⟨_, rfl, by simp at h ⊢; omega⟩
    · rename_i h; exact ⟨_, rfl, by simp at h ⊢; omega⟩
  simp only [hN, Std.bind_ok]
  have hn16 : n.val ≤ 2 ^ 16 := by rw [hn]; omega
  step with window_spec n hn16 as ⟨c, hc⟩
  have hcb := window_bounds n.val
  rw [← hc] at hcb
  have hsv := scalar_bits_val
  have hsb : JamCrypto.G1.scalarBits = 255 := rfl
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨nw, hnw⟩
  step as ⟨nb, hnb⟩
  · have := hcb.2
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have hsz : (2 : Nat) ^ 32 ≤ Usize.size := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
  have hnbv : nb.val = 2 ^ c.val := by
    rw [hnb, Nat.shiftLeft_eq, Nat.one_mul]; apply Nat.mod_eq_of_lt
    have : (2 : Nat) ^ c.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hcb.2
    omega
  have hnwv : nw.val = (JamCrypto.G1.scalarBits + c.val - 1) / c.val := by
    rw [hnw, hi3, hi2, hsv]
  step with jac_zero_spec as ⟨acc, hacc⟩
  have hnwc : nw.val * c.val ≤ 2 ^ 16 := by
    rw [hnwv, hsb]
    calc (255 + c.val - 1) / c.val * c.val ≤ 255 + c.val - 1 := Nat.div_mul_le_self _ _
      _ ≤ 2 ^ 16 := by omega
  have := outer_loop_spec acc hacc points scalars pts ks hpl hkl hpts' hks' n c nw nb
    (by rw [hn]; omega) (by rw [hn]; omega) hcb.1 hcb.2 hnwc hnbv acc 0#usize (by simp) (by have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0]; exact hacc)
  rw [hnwv, hc, hn] at this
  rw [hc, hn] at hnwv
  exact this

end Refines.JamBls12381
