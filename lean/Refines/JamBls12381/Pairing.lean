import Refines.JamBls12381.G1

/-! # The pairing (`crates/jam-bls12381/src/pairing.rs`) against jam-lean's `JamCrypto.Pairing`

The Frobenius, the final exponentiation, G2 decoding, the Miller loop and the product check. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 Refines.JamCryptoField Spec.Bls12381 Bridge

theorem fq2_pow_loop_spec {K : Usize} {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x)
    (e : Std.Array U64 K) (n : Usize) (hn : n.val = (limbsVal e.val).log2 + 1)
    (hnK : n.val ≤ 64 * K.val) (acc : fq2.Fq2) (i : Usize) (hi : i.val ≤ n.val)
    (hacc : Fq2Repr acc ((List.range' 0 i.val).foldl (fq2PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq2.one)) :
    fq2.pow_loop X e n acc i ⦃ c =>
      Fq2Repr c ((List.range' 0 n.val).foldl (fq2PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq2.one) ⦄ := by
  unfold fq2.pow_loop
  split
  · have hin : i.val < n.val := by scalar_tac
    step with fq2_sq_spec hacc as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with bit_n_spec e i2 (by scalar_tac) as ⟨b, hb⟩
    have hstep : (List.range' 0 (i.val + 1)).foldl (fq2PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq2.one =
        fq2PowStep x (limbsVal e.val) n.val
          ((List.range' 0 i.val).foldl (fq2PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq2.one) i.val := by
      rw [List.range'_1_concat, List.foldl_append]; simp
    have hbit : (limbsVal e.val >>> (n.val - 1 - i.val)) % 2 = b.val := by
      rw [Nat.shiftRight_eq_div_pow, hb, hi2, hi1]
    generalize (List.range' 0 i.val).foldl (fq2PowStep x (limbsVal e.val) n.val) JamCrypto.Pairing.Fq2.one = A at hacc ha1 hstep
    split
    · rename_i h1
      step with fq2_mul_spec ha1 hx as ⟨a2, ha2⟩
      step as ⟨i4, hi4⟩
      apply fq2_pow_loop_spec hx e n hn hnK a2 i4 (by scalar_tac)
      rw [hi4, hstep]; unfold fq2PowStep
      have : ((limbsVal e.val >>> (n.val - 1 - i.val)) % 2 == 1) = true := by rw [hbit, h1]; rfl
      rw [this]; exact ha2
    · rename_i h1
      step as ⟨i4, hi4⟩
      apply fq2_pow_loop_spec hx e n hn hnK a1 i4 (by scalar_tac)
      rw [hi4, hstep]; unfold fq2PowStep
      have hb1 : b.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
      have : ((limbsVal e.val >>> (n.val - 1 - i.val)) % 2 == 1) = false := by rw [hbit]; simpa using hb1
      rw [this]; exact ha1
  · have : i.val = n.val := by scalar_tac
    rw [this] at hacc
    simp only [WP.spec_ok]; exact hacc
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- $x^e$ for the integer $e$ (u64 limbs), as jam-lean's `Fq2.pow`. -/
@[step] theorem fq2_pow_spec {K : Usize} {X : fq2.Fq2} {x : JamCrypto.Pairing.Fq2} (hx : Fq2Repr X x)
    (e : Std.Array U64 K) (hK : 0 < K.val) (hKm : 64 * K.val ≤ Usize.max) :
    fq2.pow X e ⦃ c => Fq2Repr c (x.pow (limbsVal e.val)) ⦄ := by
  unfold fq2.pow
  step with log2_n_spec e hKm as ⟨l, hl⟩
  have hlt : l.val < 64 * K.val := by
    rw [hl]
    by_cases h0 : limbsVal e.val = 0
    · rw [h0]; simp; omega
    · exact (Nat.log2_lt h0).mpr (by have := limbsVal_lt e.val; simpa using this)
  step as ⟨n, hn⟩
  step with fq2_one_spec as ⟨one, hone⟩
  rw [fq2_pow_eq]
  have := fq2_pow_loop_spec hx e n (by rw [hn, hl]) (by scalar_tac) one 0#usize (by simp) (by simpa using hone)
  rw [show n.val = (limbsVal e.val).log2 + 1 by rw [hn, hl]] at this
  exact this

/-! ## The Frobenius and the final exponentiation -/

theorem gamma_exp_val : limbsVal pairing.GAMMA_EXP.val = (JamCrypto.Fq.P - 1) / 6 := by
  rw [Spec.Bls12381.P_eq]; unfold pairing.GAMMA_EXP; simp [limbsVal, Std.Array.make]

theorem frob_gammas_loop_spec {G : fq2.Fq2} {g : JamCrypto.Pairing.Fq2} (hg : Fq2Repr G g)
    (arr : Std.Array fq2.Fq2 6#usize) (i : Usize) (hi1 : 1 ≤ i.val) (hi : i.val ≤ 6)
    (harr : ∀ k (hk : k < arr.val.length), k < i.val → Fq2Repr arr.val[k] (gpow g k)) :
    pairing.frob_gammas_loop G arr i ⦃ r =>
      ∀ k (hk : k < r.val.length), k < 6 → Fq2Repr r.val[k] (gpow g k) ⦄ := by
  unfold pairing.frob_gammas_loop
  split
  · have hi6 : i.val < 6 := by scalar_tac
    step as ⟨i1, hi1'⟩
    step as ⟨f, hf⟩
    have hlen : arr.val.length = 6 := by simp
    have hfr : Fq2Repr f (gpow g i1.val) := by
      rw [hf]; exact harr i1.val (by rw [hlen]; scalar_tac) (by scalar_tac)
    step with fq2_mul_spec hfr hg as ⟨f1, hf1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    apply frob_gammas_loop_spec hg a i2 (by scalar_tac) (by scalar_tac)
    intro k hk hki
    have hka : k < arr.val.length := by rw [hlen]; simp at hk; exact hk
    simp only [ha, Std.Array.set_val_eq] at hk ⊢
    by_cases hkk : k = i.val
    · subst hkk
      rw [List.getElem_set_self]
      have : i.val = i1.val + 1 := by scalar_tac
      rw [this]; exact hf1
    · rw [List.getElem_set_ne (by omega)]
      exact harr k hka (by scalar_tac)
  · have : i.val = 6 := by scalar_tac
    simp only [WP.spec_ok]
    intro k hk hk6
    exact harr k hk (by omega)
termination_by 6 - i.val
decreasing_by scalar_decr_tac

/-- $\gamma^0, \dots, \gamma^5$ as jam-lean's `frobGammas` builds them. -/
@[step] theorem frob_gammas_spec :
    pairing.frob_gammas ⦃ r =>
      ∀ k (hk : k < r.val.length), k < 6 → Fq2Repr r.val[k] (gpow JamCrypto.Pairing.frobGamma k) ⦄ := by
  unfold pairing.frob_gammas
  step with fq_one_spec as ⟨o, ho⟩
  step with fq2_pow_spec (X := { a := o, b := o }) (x := ⟨1, 1⟩) ⟨ho, ho⟩ pairing.GAMMA_EXP (by simp) (by scalar_tac) as ⟨gm, hgm⟩
  rw [gamma_exp_val, ← frobGamma_eq] at hgm
  step with fq2_one_spec as ⟨one, hone⟩
  apply frob_gammas_loop_spec hgm _ 1#usize (by simp) (by simp)
  intro k hk hk1
  have : k = 0 := by simp at hk1; omega
  subst this
  simp only [Std.Array.repeat_val, List.getElem_replicate]
  exact hone

/-- The Frobenius $f \mapsto f^q$, as jam-lean's `Pairing.frob`. -/
@[step] theorem frob_spec {F : fq12.Fq12} {f : JamCrypto.Pairing.Fq12} (hf : Fq12Repr F f) :
    pairing.frob F ⦃ c => Fq12Repr c (JamCrypto.Pairing.frob f) ⦄ := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩⟩ := hf
  unfold pairing.frob
  step with frob_gammas_spec as ⟨g, hg⟩
  have hlen : g.val.length = 6 := by simp
  have hgk : ∀ k (hk : k < 6), Fq2Repr (g.val[k]'(by rw [hlen]; exact hk)) (gpow JamCrypto.Pairing.frobGamma k) :=
    fun k hk => hg k (by rw [hlen]; exact hk) hk
  step with fq2_conj_spec h00 as ⟨a0, ha0⟩
  step as ⟨g0, hg0⟩
  rw [show g0 = g.val[0]'(by rw [hlen]; omega) by rw [hg0]] at *
  step with fq2_mul_spec ha0 (hgk 0 (by omega)) as ⟨r0, hr0⟩
  step with fq2_conj_spec h01 as ⟨a1, ha1⟩
  step as ⟨g2, hg2⟩
  rw [show g2 = g.val[2]'(by rw [hlen]; omega) by rw [hg2]] at *
  step with fq2_mul_spec ha1 (hgk 2 (by omega)) as ⟨r1, hr1⟩
  step with fq2_conj_spec h02 as ⟨a2, ha2⟩
  step as ⟨g4, hg4⟩
  rw [show g4 = g.val[4]'(by rw [hlen]; omega) by rw [hg4]] at *
  step with fq2_mul_spec ha2 (hgk 4 (by omega)) as ⟨r2, hr2⟩
  step with fq2_conj_spec h10 as ⟨b0, hb0⟩
  step as ⟨g1, hg1⟩
  rw [show g1 = g.val[1]'(by rw [hlen]; omega) by rw [hg1]] at *
  step with fq2_mul_spec hb0 (hgk 1 (by omega)) as ⟨s0, hs0⟩
  step with fq2_conj_spec h11 as ⟨b1, hb1⟩
  step as ⟨g3, hg3⟩
  rw [show g3 = g.val[3]'(by rw [hlen]; omega) by rw [hg3]] at *
  step with fq2_mul_spec hb1 (hgk 3 (by omega)) as ⟨s1, hs1⟩
  step with fq2_conj_spec h12 as ⟨b2, hb2⟩
  step as ⟨g5, hg5⟩
  rw [show g5 = g.val[5]'(by rw [hlen]; omega) by rw [hg5]] at *
  step with fq2_mul_spec hb2 (hgk 5 (by omega)) as ⟨s2, hs2⟩
  rw [frob_eq]
  exact ⟨⟨hr0, hr1, hr2⟩, ⟨hs0, hs1, hs2⟩⟩

theorem bls_x_val : limbsVal pairing.BLS_X.val = JamCrypto.Pairing.blsX := by
  rw [blsX_eq]; unfold pairing.BLS_X; simp [limbsVal, Std.Array.make]

@[step] theorem pow_x_spec {F : fq12.Fq12} {f : JamCrypto.Pairing.Fq12} (hf : Fq12Repr F f) :
    pairing.pow_x F ⦃ c => Fq12Repr c (JamCrypto.Pairing.powX f) ⦄ := by
  unfold pairing.pow_x
  step with fq12_pow_spec hf pairing.BLS_X (by simp) (by scalar_tac) as ⟨p, hp⟩
  rw [bls_x_val] at hp
  rw [powX_eq]
  exact fq12_conj_spec hp

/-- **The final exponentiation**, as jam-lean's `Pairing.finalExp`. -/
@[step] theorem final_exp_spec {F : fq12.Fq12} {f : JamCrypto.Pairing.Fq12} (hf : Fq12Repr F f) :
    pairing.final_exp F ⦃ c => Fq12Repr c (JamCrypto.Pairing.finalExp f) ⦄ := by
  unfold pairing.final_exp
  rw [finalExp_eq]
  step with fq12_conj_spec hf as ⟨a, ha⟩
  step with fq12_inv_spec hf as ⟨b, hb⟩
  step with fq12_mul_spec ha hb as ⟨f1, hf1⟩
  replace hf1 : Fq12Repr f1 (feF1 f) := hf1
  step with frob_spec hf1 as ⟨c3, hc3⟩
  step with frob_spec hc3 as ⟨c4, hc4⟩
  step with fq12_mul_spec hc4 hf1 as ⟨f2, hf2⟩
  replace hf2 : Fq12Repr f2 (feF2 f) := hf2
  step with pow_x_spec hf2 as ⟨c5, hc5⟩
  step with fq12_conj_spec hf2 as ⟨c6, hc6⟩
  step with fq12_mul_spec hc5 hc6 as ⟨t0, ht0⟩
  replace ht0 : Fq12Repr t0 (feT0 f) := ht0
  step with pow_x_spec ht0 as ⟨c7, hc7⟩
  step with fq12_conj_spec ht0 as ⟨c8, hc8⟩
  step with fq12_mul_spec hc7 hc8 as ⟨t1, ht1⟩
  replace ht1 : Fq12Repr t1 (feT1 f) := ht1
  step with pow_x_spec ht1 as ⟨c9, hc9⟩
  step with frob_spec ht1 as ⟨c10, hc10⟩
  step with fq12_mul_spec hc9 hc10 as ⟨t2, ht2⟩
  replace ht2 : Fq12Repr t2 (feT2 f) := ht2
  step with pow_x_spec ht2 as ⟨c12, hc12⟩
  step with pow_x_spec hc12 as ⟨c13, hc13⟩
  step with frob_spec ht2 as ⟨c14, hc14⟩
  step with frob_spec hc14 as ⟨c15, hc15⟩
  step with fq12_mul_spec hc13 hc15 as ⟨c16, hc16⟩
  step with fq12_conj_spec ht2 as ⟨c17, hc17⟩
  step with fq12_mul_spec hc16 hc17 as ⟨t3, ht3⟩
  replace ht3 : Fq12Repr t3 (feT3 f) := ht3
  step with fq12_sq_spec hf2 as ⟨c18, hc18⟩
  step with fq12_mul_spec hc18 hf2 as ⟨c19, hc19⟩
  exact fq12_mul_spec ht3 hc19

end Refines.JamBls12381
