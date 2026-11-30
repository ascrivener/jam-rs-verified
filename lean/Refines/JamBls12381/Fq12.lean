import Refines.JamBls12381.Fq6
import Refines.JamCryptoField.Divide

/-! # $\mathbb{F}_{q^{12}}$ (`crates/jam-bls12381/src/fq12.rs`) against jam-lean's `Pairing.Fq12`

`Fq12Repr`: the two $\mathbb{F}_{q^6}$ coordinates, componentwise. Every operation, with no
hypotheses (for `pow`, a nonempty exponent array). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 Refines.JamCryptoField Spec.Bls12381 Bridge

/-- The Rust $\mathbb{F}_{q^{12}}$ element represents jam-lean's, coordinate by coordinate. -/
def Fq12Repr (X : fq12.Fq12) (x : JamCrypto.Pairing.Fq12) : Prop := Fq6Repr X.d0 x.d0 ∧ Fq6Repr X.d1 x.d1

@[step] theorem fq12_one_spec : fq12.one ⦃ c => Fq12Repr c JamCrypto.Pairing.Fq12.one ⦄ := by
  unfold fq12.one
  step with fq6_one_spec as ⟨a, ha⟩
  step with fq6_zero_spec as ⟨b, hb⟩
  rw [fq12_one_eq]; exact ⟨ha, hb⟩

@[step] theorem fq12_of_fq2_spec {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x) :
    fq12.of_fq2 X ⦃ c => Fq12Repr c (JamCrypto.Pairing.Fq12.ofFq2 x) ⦄ := by
  unfold fq12.of_fq2
  step with fq2_zero_spec as ⟨z, hz⟩
  step with fq6_zero_spec as ⟨z6, hz6⟩
  rw [fq12_ofFq2_eq]; exact ⟨⟨hx, hz, hz⟩, hz6⟩

@[step] theorem fq12_add_spec {X Y : fq12.Fq12} {x y : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x)
    (hy : Fq12Repr Y y) : fq12.add X Y ⦃ c => Fq12Repr c (x.add y) ⦄ := by
  unfold fq12.add
  step with fq6_add_spec hx.1 hy.1 as ⟨a, ha⟩
  step with fq6_add_spec hx.2 hy.2 as ⟨b, hb⟩
  rw [fq12_add_eq]; exact ⟨ha, hb⟩

@[step] theorem fq12_mul_spec {X Y : fq12.Fq12} {x y : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x)
    (hy : Fq12Repr Y y) : fq12.mul X Y ⦃ c => Fq12Repr c (x.mul y) ⦄ := by
  unfold fq12.mul
  step with fq6_mul_spec hx.1 hy.1 as ⟨t0, ht0⟩
  step with fq6_mul_spec hx.2 hy.2 as ⟨t1, ht1⟩
  step with fq6_add_spec hx.1 hx.2 as ⟨u, hu⟩
  step with fq6_add_spec hy.1 hy.2 as ⟨v, hv⟩
  step with fq6_mul_spec hu hv as ⟨m, hm⟩
  step with fq6_mul_v_spec ht1 as ⟨w, hw⟩
  step with fq6_add_spec ht0 hw as ⟨a, ha⟩
  step with fq6_add_spec ht0 ht1 as ⟨s, hs⟩
  step with fq6_sub_spec hm hs as ⟨b, hb⟩
  rw [fq12_mul_eq]; exact ⟨ha, hb⟩

@[step] theorem fq12_sq_spec {X : fq12.Fq12} {x : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x) :
    fq12.sq X ⦃ c => Fq12Repr c x.sq ⦄ := by
  unfold fq12.sq; rw [fq12_sq_eq]; exact fq12_mul_spec hx hx

@[step] theorem fq12_scale_spec {X : fq12.Fq12} {x : JamCrypto.Pairing.Fq12} {K : jam_crypto_field.fq.Fq}
    {k : Nat} (hx : Fq12Repr X x) (hk : FqRepr K k) : fq12.scale X K ⦃ c => Fq12Repr c (x.scale k) ⦄ := by
  unfold fq12.scale
  step with fq6_scale_spec hx.1 hk as ⟨a, ha⟩
  step with fq6_scale_spec hx.2 hk as ⟨b, hb⟩
  rw [fq12_scale_eq]; exact ⟨ha, hb⟩

@[step] theorem fq12_conj_spec {X : fq12.Fq12} {x : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x) :
    fq12.conj X ⦃ c => Fq12Repr c x.conj ⦄ := by
  unfold fq12.conj
  step with fq6_neg_spec hx.2 as ⟨b, hb⟩
  rw [fq12_conj_eq]; exact ⟨hx.1, hb⟩

@[step] theorem fq12_inv_spec {X : fq12.Fq12} {x : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x) :
    fq12.inv X ⦃ c => Fq12Repr c x.inv ⦄ := by
  unfold fq12.inv
  step with fq6_mul_spec hx.1 hx.1 as ⟨a0, ha0⟩
  step with fq6_mul_spec hx.2 hx.2 as ⟨a1, ha1⟩
  step with fq6_mul_v_spec ha1 as ⟨a2, ha2⟩
  step with fq6_sub_spec ha0 ha2 as ⟨d, hd⟩
  step with fq6_inv_spec hd as ⟨di, hdi⟩
  step with fq6_mul_spec hx.1 hdi as ⟨r0, hr0⟩
  step with fq6_mul_spec hx.2 hdi as ⟨m, hm⟩
  step with fq6_neg_spec hm as ⟨r1, hr1⟩
  rw [fq12_inv_eq]; exact ⟨hr0, hr1⟩

@[step] theorem fq12_eq_spec {X Y : fq12.Fq12} {x y : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x)
    (hy : Fq12Repr Y y) : fq12.eq X Y ⦃ r => r = (x == y) ⦄ := by
  unfold fq12.eq
  rw [fq12_beq_eq]
  step with fq6_eq_spec hx.1 hy.1 as ⟨r0, hr0⟩
  subst hr0
  cases x.d0 == y.d0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, WP.spec_ok]
  · simp only [↓reduceIte, Bool.true_and]
    exact fq6_eq_spec hx.2 hy.2

theorem fq12_pow_loop_spec {K : Usize} {X : fq12.Fq12} {x : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x)
    (e : Std.Array U64 K) (n : Usize) (hn : n.val = (limbsVal e.val).log2 + 1)
    (hnK : n.val ≤ 64 * K.val) (acc : fq12.Fq12) (i : Usize) (hi : i.val ≤ n.val)
    (hacc : Fq12Repr acc ((List.range' 0 i.val).foldl (fq12PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq12.one)) :
    fq12.pow_loop X e n acc i ⦃ c =>
      Fq12Repr c ((List.range' 0 n.val).foldl (fq12PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq12.one) ⦄ := by
  unfold fq12.pow_loop
  split
  · have hin : i.val < n.val := by scalar_tac
    step with fq12_sq_spec hacc as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with bit_n_spec e i2 (by scalar_tac) as ⟨b, hb⟩
    have hstep : (List.range' 0 (i.val + 1)).foldl (fq12PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq12.one =
        fq12PowStep x (limbsVal e.val) n.val
          ((List.range' 0 i.val).foldl (fq12PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq12.one) i.val := by
      rw [List.range'_1_concat, List.foldl_append]; simp
    have hbit : (limbsVal e.val >>> (n.val - 1 - i.val)) % 2 = b.val := by
      rw [Nat.shiftRight_eq_div_pow, hb, hi2, hi1]
    generalize (List.range' 0 i.val).foldl (fq12PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq12.one = A at hacc ha1 hstep
    split
    · rename_i h1
      step with fq12_mul_spec ha1 hx as ⟨a2, ha2⟩
      step as ⟨i4, hi4⟩
      apply fq12_pow_loop_spec hx e n hn hnK a2 i4 (by scalar_tac)
      rw [hi4, hstep]; unfold fq12PowStep
      have : ((limbsVal e.val >>> (n.val - 1 - i.val)) % 2 == 1) = true := by
        rw [hbit, h1]; rfl
      rw [this]; exact ha2
    · rename_i h1
      step as ⟨i4, hi4⟩
      apply fq12_pow_loop_spec hx e n hn hnK a1 i4 (by scalar_tac)
      rw [hi4, hstep]; unfold fq12PowStep
      have hb1 : b.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
      have : ((limbsVal e.val >>> (n.val - 1 - i.val)) % 2 == 1) = false := by
        rw [hbit]; simpa using hb1
      rw [this]; exact ha1
  · have : i.val = n.val := by scalar_tac
    rw [this] at hacc
    simp only [WP.spec_ok]; exact hacc
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- $x^e$ for the integer $e$ (u64 limbs), as jam-lean's `Fq12.pow`. -/
@[step] theorem fq12_pow_spec {K : Usize} {X : fq12.Fq12} {x : JamCrypto.Pairing.Fq12} (hx : Fq12Repr X x)
    (e : Std.Array U64 K) (hK : 0 < K.val) (hKm : 64 * K.val ≤ Usize.max) :
    fq12.pow X e ⦃ c => Fq12Repr c (x.pow (limbsVal e.val)) ⦄ := by
  unfold fq12.pow
  step with log2_n_spec e hKm as ⟨l, hl⟩
  have hlt : l.val < 64 * K.val := by
    rw [hl]
    by_cases h0 : limbsVal e.val = 0
    · rw [h0]; simp; omega
    · exact (Nat.log2_lt h0).mpr (by have := limbsVal_lt e.val; simpa using this)
  step as ⟨n, hn⟩
  step with fq12_one_spec as ⟨one, hone⟩
  rw [fq12_pow_eq]
  have := fq12_pow_loop_spec hx e n (by rw [hn, hl]) (by scalar_tac) one 0#usize (by simp) (by simpa using hone)
  rw [show n.val = (limbsVal e.val).log2 + 1 by rw [hn, hl]] at this
  exact this

end Refines.JamBls12381
