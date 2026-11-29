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
decreasing_by all_goals scalar_decr_tac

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

/-! ## The Miller loop -/

/-- A Rust line-coefficient pair represents jam-lean's, componentwise. -/
def LRepr (L : fq12.Fq12 × fq12.Fq12) (l : JamCrypto.Pairing.Fq12 × JamCrypto.Pairing.Fq12) : Prop :=
  Fq12Repr L.1 l.1 ∧ Fq12Repr L.2 l.2

/-- The Rust G2 point represents jam-lean's: the coordinates, and the same identity flag. -/
def G2Repr (Q : pairing.G2) (q : JamCrypto.Pairing.G2) : Prop :=
  Fq2Repr Q.x q.x ∧ Fq2Repr Q.y q.y ∧ Q.inf = q.inf

@[step] theorem w_spec : pairing.w ⦃ c => Fq12Repr c JamCrypto.Pairing.w ⦄ := by
  unfold pairing.w
  step with fq6_zero_spec as ⟨z, hz⟩
  step with fq6_one_spec as ⟨o, ho⟩
  rw [w_eq]; exact ⟨hz, ho⟩

theorem coeffs_spec {Lam XT YT : fq2.Fq2} {lam xt yt : JamCrypto.Pairing.Fq2} {WI WI3 : fq12.Fq12}
    (hl : Fq2Repr Lam lam) (hx : Fq2Repr XT xt) (hy : Fq2Repr YT yt)
    (hw : Fq12Repr WI JamCrypto.Pairing.wInv) (hw3 : Fq12Repr WI3 JamCrypto.Pairing.wInv3) :
    pairing.coeffs Lam XT YT WI WI3 ⦃ r => LRepr r (lineCoeffs lam xt yt) ⦄ := by
  unfold pairing.coeffs
  step with fq2_neg_spec hl as ⟨a, ha⟩
  step with fq12_of_fq2_spec ha as ⟨b, hb⟩
  step with fq12_mul_spec hb hw as ⟨c, hc⟩
  step with fq2_mul_spec hl hx as ⟨d, hd⟩
  step with fq2_sub_spec hd hy as ⟨e, he⟩
  step with fq12_of_fq2_spec he as ⟨f, hf⟩
  step with fq12_mul_spec hf hw3 as ⟨g, hg⟩
  exact ⟨hc, hg⟩

theorem log2_bls_x_spec : jam_crypto_field.limbs.log2_n pairing.BLS_X ⦃ n =>
    n.val = JamCrypto.Pairing.blsX.log2 ⦄ := by
  have := log2_n_spec pairing.BLS_X (by scalar_tac)
  rw [bls_x_val] at this; exact this

theorem log2_bls_x : JamCrypto.Pairing.blsX.log2 = 63 := by
  have h0 : JamCrypto.Pairing.blsX ≠ 0 := by rw [blsX_eq]; decide
  apply le_antisymm
  · have := (Nat.log2_lt h0 (k := 64)).mpr (by rw [blsX_eq]; norm_num); omega
  · exact (Nat.le_log2 h0).mpr (by rw [blsX_eq]; norm_num)

theorem lines_loop_spec {QX QY : fq2.Fq2} {q : JamCrypto.Pairing.G2} (hqx : Fq2Repr QX q.x)
    (hqy : Fq2Repr QY q.y) {WI WI3 : fq12.Fq12} (hw : Fq12Repr WI JamCrypto.Pairing.wInv)
    (hw3 : Fq12Repr WI3 JamCrypto.Pairing.wInv3) {T : jam_crypto_field.fq.Fq} (ht : FqRepr T 3)
    (out : alloc.vec.Vec (fq12.Fq12 × fq12.Fq12)) (TX TY : fq2.Fq2) (n i : Usize)
    (hn : n.val = JamCrypto.Pairing.blsX.log2) (hi : i.val ≤ n.val)
    (hs : List.Forall₂ LRepr out.val
        ((List.range' 0 i.val).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y)).1.toList ∧
      Fq2Repr TX ((List.range' 0 i.val).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y)).2.1 ∧
      Fq2Repr TY ((List.range' 0 i.val).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y)).2.2)
    (hlen : out.length ≤ 2 * i.val) :
    pairing.lines_loop QX QY WI WI3 T out TX TY n i ⦃ r =>
      List.Forall₂ LRepr r.val (JamCrypto.Pairing.lines q).toList ⦄ := by
  unfold pairing.lines_loop
  have h63 := log2_bls_x
  split
  · have hin : i.val < n.val := by scalar_tac
    obtain ⟨hout, htx, hty⟩ := hs
    have hstep : (List.range' 0 (i.val + 1)).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y) =
        linesStep q JamCrypto.Pairing.blsX
          ((List.range' 0 i.val).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y)) i.val := by
      rw [List.range'_1_concat, List.foldl_append]; simp
    generalize (List.range' 0 i.val).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y) = S at hout htx hty hstep
    obtain ⟨sout, stx, sty⟩ := S
    simp only at hout htx hty
    step with fq2_sq_spec htx as ⟨f, hf⟩
    step with fq2_scale_spec hf ht as ⟨f1, hf1⟩
    step with fq2_add_spec hty hty as ⟨f2, hf2⟩
    step with fq2_inv_spec hf2 as ⟨f3, hf3⟩
    step with fq2_mul_spec hf1 hf3 as ⟨lam, hlam⟩
    replace hlam : Fq2Repr lam (g2DblLam stx sty) := hlam
    step with coeffs_spec hlam htx hty hw hw3 as ⟨pc, hpc⟩
    have hol : out.length < Usize.max := by
      have : n.val ≤ 63 := by rw [hn, h63]
      have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
      omega
    step with alloc.vec.Vec.push_spec out pc hol as ⟨out1, hout1⟩
    step with fq2_sq_spec hlam as ⟨f4, hf4⟩
    step with fq2_add_spec htx htx as ⟨f5, hf5⟩
    step with fq2_sub_spec hf4 hf5 as ⟨x3, hx3⟩
    replace hx3 : Fq2Repr x3 (g2DblX stx sty) := hx3
    step with fq2_sub_spec htx hx3 as ⟨f6, hf6⟩
    step with fq2_mul_spec hlam hf6 as ⟨f7, hf7⟩
    step with fq2_sub_spec hf7 hty as ⟨y3, hy3⟩
    replace hy3 : Fq2Repr y3 (g2DblY stx sty) := hy3
    have hout1' : List.Forall₂ LRepr out1.val (linesDbl (sout, stx, sty)).1.toList := by
      rw [hout1]; unfold linesDbl; simp only [Array.toList_push]
      exact List.rel_append hout (List.Forall₂.cons hpc List.Forall₂.nil)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with bit_n_spec pairing.BLS_X i2 (by scalar_tac) as ⟨b, hb⟩
    have hbit : (JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i.val)) % 2 = b.val := by
      rw [Nat.shiftRight_eq_div_pow, hb, bls_x_val, hi2, hi1, hn]
    split
    · rename_i h1
      step with fq2_sub_spec hqy hy3 as ⟨f8, hf8⟩
      step with fq2_sub_spec hqx hx3 as ⟨f9, hf9⟩
      step with fq2_inv_spec hf9 as ⟨f10, hf10⟩
      step with fq2_mul_spec hf8 hf10 as ⟨lam1, hlam1⟩
      replace hlam1 : Fq2Repr lam1 (g2AddLam q (g2DblX stx sty) (g2DblY stx sty)) := hlam1
      step with coeffs_spec hlam1 hx3 hy3 hw hw3 as ⟨pc1, hpc1⟩
      have hol1 : out1.length < Usize.max := by
        have : out1.length = out.length + 1 := by simp [hout1]
        have : n.val ≤ 63 := by rw [hn, h63]
        have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
        omega
      step with alloc.vec.Vec.push_spec out1 pc1 hol1 as ⟨out3, hout3⟩
      step with fq2_sq_spec hlam1 as ⟨f11, hf11⟩
      step with fq2_sub_spec hf11 hx3 as ⟨f12, hf12⟩
      step with fq2_sub_spec hf12 hqx as ⟨x31, hx31⟩
      replace hx31 : Fq2Repr x31 (g2AddX q (g2DblX stx sty) (g2DblY stx sty)) := hx31
      step with fq2_sub_spec hx3 hx31 as ⟨f13, hf13⟩
      step with fq2_mul_spec hlam1 hf13 as ⟨f14, hf14⟩
      step with fq2_sub_spec hf14 hy3 as ⟨y31, hy31⟩
      replace hy31 : Fq2Repr y31 (g2AddY q (g2DblX stx sty) (g2DblY stx sty)) := hy31
      step as ⟨i4, hi4⟩
      have hc : ((JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i.val)) % 2 == 1) = true := by
        rw [hbit, h1]; rfl
      apply lines_loop_spec hqx hqy hw hw3 ht out3 x31 y31 n i4 hn (by scalar_tac)
      · rw [hi4, hstep]; unfold linesStep; rw [hc, ite_eq_left_of_eq_true _ _ (eq_self true)]
        refine ⟨?_, hx31, hy31⟩
        rw [hout3]; unfold linesAdd; simp only [Array.toList_push]
        exact List.rel_append hout1' (List.Forall₂.cons hpc1 List.Forall₂.nil)
      · simp [hout3, hout1]; scalar_tac
    · rename_i h1
      step as ⟨i4, hi4⟩
      have hb1 : b.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
      have hc : ((JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i.val)) % 2 == 1) = false := by
        rw [hbit]; simpa using hb1
      apply lines_loop_spec hqx hqy hw hw3 ht out1 x3 y3 n i4 hn (by scalar_tac)
      · rw [hi4, hstep]; unfold linesStep; rw [hc, ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
        exact ⟨hout1', hx3, hy3⟩
      · simp [hout1]; scalar_tac
  · have : i.val = n.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [lines_eq, ← hn, ← this]; exact hs.1
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- The line coefficients of the Miller steps, as jam-lean's `Pairing.lines`. -/
@[step] theorem lines_spec {Q : pairing.G2} {q : JamCrypto.Pairing.G2} (hq : G2Repr Q q) :
    pairing.lines Q ⦃ r => List.Forall₂ LRepr r.val (JamCrypto.Pairing.lines q).toList ⦄ := by
  unfold pairing.lines
  step with w_spec as ⟨w, hw⟩
  step with fq12_inv_spec hw as ⟨wi, hwi⟩
  rw [← wInv_eq] at hwi
  step with fq12_mul_spec hwi hwi as ⟨w2, hw2⟩
  step with fq12_mul_spec hwi hw2 as ⟨wi3, hwi3⟩
  rw [← wInv3_eq] at hwi3
  step with fq_from_u64_spec 3#u64 as ⟨three, hthree⟩
  step with log2_bls_x_spec as ⟨n, hn⟩
  apply lines_loop_spec hq.1 hq.2.1 hwi hwi3 hthree _ Q.x Q.y n 0#usize hn (by simp)
  · simp; exact ⟨hq.1, hq.2.1⟩
  · simp

/-- The state of `lines` after $i$ steps. -/
abbrev linesFold (q : JamCrypto.Pairing.G2) (i : Nat) : LinesState :=
  (List.range' 0 i).foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y)

/-- The state of `miller`'s loop after $i$ steps. -/
abbrev millerFold (p : JamCrypto.G1.Aff) (ls : Array (JamCrypto.Pairing.Fq12 × JamCrypto.Pairing.Fq12))
    (i : Nat) : JamCrypto.Pairing.Fq12 × Nat :=
  (List.range' 0 i).foldl (millerStep p ls JamCrypto.Pairing.blsX) (JamCrypto.Pairing.Fq12.one, 0)

/-- Bit $i$ of the Miller loop (from the top). -/
abbrev mbit (i : Nat) : Bool :=
  (JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i)) % 2 == 1

theorem foldl_range'_succ {σ : Type} (f : σ → Nat → σ) (s : σ) (i : Nat) :
    (List.range' 0 (i + 1)).foldl f s = f ((List.range' 0 i).foldl f s) i := by
  rw [List.range'_1_concat, List.foldl_append]; simp

theorem linesFold_size_succ (q : JamCrypto.Pairing.G2) (i : Nat) :
    (linesFold q (i + 1)).1.size = (linesFold q i).1.size + (if mbit i = true then 2 else 1) := by
  simp only [linesFold]
  rw [foldl_range'_succ]
  generalize List.foldl (linesStep q JamCrypto.Pairing.blsX) (#[], q.x, q.y) (List.range' 0 i) = S
  unfold linesStep mbit
  split <;> simp [linesAdd, linesDbl, *]

theorem linesFold_size_mono (q : JamCrypto.Pairing.G2) {i j : Nat} (h : i ≤ j) :
    (linesFold q i).1.size ≤ (linesFold q j).1.size := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [linesFold_size_succ]; split <;> omega
    · have : i = j + 1 := by omega
      subst this; exact le_refl _

theorem millerFold_k (p : JamCrypto.G1.Aff) (ls : Array (JamCrypto.Pairing.Fq12 × JamCrypto.Pairing.Fq12))
    (q : JamCrypto.Pairing.G2) (i : Nat) : (millerFold p ls i).2 = (linesFold q i).1.size := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [linesFold_size_succ, ← ih]
    simp only [millerFold]
    rw [foldl_range'_succ]
    generalize List.foldl (millerStep p ls JamCrypto.Pairing.blsX) (JamCrypto.Pairing.Fq12.one, 0)
      (List.range' 0 i) = M
    unfold millerStep mbit
    split <;> simp [*]

theorem lines_size (q : JamCrypto.Pairing.G2) :
    (JamCrypto.Pairing.lines q).size = (linesFold q JamCrypto.Pairing.blsX.log2).1.size := by
  rw [lines_eq]

@[step] theorem eval_line_spec {L : fq12.Fq12 × fq12.Fq12} {l : JamCrypto.Pairing.Fq12 × JamCrypto.Pairing.Fq12}
    (hl : LRepr L l) {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) :
    pairing.eval_line L A ⦃ r => Fq12Repr r (evalLineAt a l) ⦄ := by
  obtain ⟨L1, L2⟩ := L
  obtain ⟨h1, h2⟩ := hl
  unfold pairing.eval_line
  simp only
  step with fq12_scale_spec h1 ha.1 as ⟨f2, hf2⟩
  step with fq12_add_spec h2 hf2 as ⟨m, hm⟩
  step with fq_zero_spec as ⟨z, hz⟩
  step with fq2_add_spec hm.1.1 (Y := { a := A.y, b := z }) (y := ⟨a.y, 0⟩) ⟨ha.2.1, hz⟩ as ⟨c0, hc0⟩
  exact ⟨⟨hc0, hm.1.2.1, hm.1.2.2⟩, hm.2⟩

theorem miller_loop_spec {X Y : jam_crypto_field.fq.Fq} {B : Bool} {a : JamCrypto.G1.Aff}
    (ha : AffRepr ⟨X, Y, B⟩ a) (q : JamCrypto.Pairing.G2)
    (ls : alloc.vec.Vec (fq12.Fq12 × fq12.Fq12)) (hls : List.Forall₂ LRepr ls.val (JamCrypto.Pairing.lines q).toList)
    (F : fq12.Fq12) (k n i : Usize) (hn : n.val = JamCrypto.Pairing.blsX.log2) (hi : i.val ≤ n.val)
    (hF : Fq12Repr F (millerFold a (JamCrypto.Pairing.lines q) i.val).1)
    (hk : k.val = (linesFold q i.val).1.size) :
    pairing.miller_loop X Y B ls F k n i ⦃ r =>
      Fq12Repr r (millerFold a (JamCrypto.Pairing.lines q) JamCrypto.Pairing.blsX.log2).1 ⦄ := by
  unfold pairing.miller_loop
  have h63 := log2_bls_x
  have hlen : ls.val.length = (JamCrypto.Pairing.lines q).size := by
    rw [hls.length_eq]; simp
  split
  · have hin : i.val < n.val := by scalar_tac
    have hsz := linesFold_size_succ q i.val
    have hmono := linesFold_size_mono q (i := i.val + 1) (j := JamCrypto.Pairing.blsX.log2) (by omega)
    have htot := lines_size q
    have hk0 : k.val < ls.val.length := by rw [hlen, htot]; split at hsz <;> omega
    have hget : ∀ j (hj : j < ls.val.length), LRepr ls.val[j] (JamCrypto.Pairing.lines q)[j]! := by
      intro j hj
      have hj' : j < (JamCrypto.Pairing.lines q).size := by rw [← hlen]; exact hj
      rw [getElem!_pos (JamCrypto.Pairing.lines q) j hj']
      have := hls.get hj (by rw [← hls.length_eq]; exact hj)
      simpa using this
    have hstepeq : millerFold a (JamCrypto.Pairing.lines q) (i.val + 1) =
        millerStep a (JamCrypto.Pairing.lines q) JamCrypto.Pairing.blsX
          (millerFold a (JamCrypto.Pairing.lines q) i.val) i.val :=
      foldl_range'_succ (millerStep a (JamCrypto.Pairing.lines q) JamCrypto.Pairing.blsX)
        (JamCrypto.Pairing.Fq12.one, 0) i.val
    have hk' : (millerFold a (JamCrypto.Pairing.lines q) i.val).2 = k.val := by
      rw [hk, millerFold_k a _ q]
    generalize hM : millerFold a (JamCrypto.Pairing.lines q) i.val = M at hF hk' hstepeq
    obtain ⟨Mf, Mk⟩ := M
    simp only at hF hk'
    step with fq12_sq_spec hF as ⟨f3, hf3⟩
    step as ⟨p0, hp0⟩
    step with eval_line_spec (L := p0) (l := (JamCrypto.Pairing.lines q)[k.val]!)
      (by rw [hp0]; exact hget k.val hk0) ha as ⟨f4, hf4⟩
    step with fq12_mul_spec hf3 hf4 as ⟨f5, hf5⟩
    step as ⟨k1, hk1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with bit_n_spec pairing.BLS_X i2 (by scalar_tac) as ⟨b, hb⟩
    have hbit : (JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i.val)) % 2 = b.val := by
      rw [Nat.shiftRight_eq_div_pow, hb, bls_x_val, hi2, hi1, hn]
    split
    · rename_i h1
      have hc : mbit i.val = true := by simp only [mbit]; rw [hbit, h1]; rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hsz
      have hk1l : k1.val < ls.val.length := by rw [hlen, htot, hk1]; omega
      step as ⟨p1, hp1⟩
      step with eval_line_spec (L := p1) (l := (JamCrypto.Pairing.lines q)[k1.val]!)
        (by rw [hp1]; exact hget k1.val hk1l) ha as ⟨f7, hf7⟩
      step with fq12_mul_spec hf5 hf7 as ⟨f8, hf8⟩
      step as ⟨k3, hk3⟩
      step as ⟨i4, hi4⟩
      apply miller_loop_spec ha q ls hls f8 k3 n i4 hn (by scalar_tac)
      · rw [hi4, hstepeq]; unfold millerStep
        have hc' : ((JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i.val)) % 2 == 1) = true := hc
        rw [hc', ite_eq_left_of_eq_true _ _ (eq_self true)]
        show Fq12Repr f8 ((Mf.sq.mul (evalLineAt a (JamCrypto.Pairing.lines q)[Mk]!)).mul
          (evalLineAt a (JamCrypto.Pairing.lines q)[Mk + 1]!))
        rw [hk', ← hk1]
        exact hf8
      · rw [hi4, hk3, hk1, hsz, hk]
    · rename_i h1
      have hb1 : b.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
      have hc : mbit i.val = false := by simp only [mbit]; rw [hbit]; simpa using hb1
      rw [hc] at hsz
      step as ⟨i4, hi4⟩
      apply miller_loop_spec ha q ls hls f5 k1 n i4 hn (by scalar_tac)
      · rw [hi4, hstepeq]; unfold millerStep
        have hc' : ((JamCrypto.Pairing.blsX >>> (JamCrypto.Pairing.blsX.log2 - 1 - i.val)) % 2 == 1) = false := hc
        rw [hc', ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
        show Fq12Repr f5 (Mf.sq.mul (evalLineAt a (JamCrypto.Pairing.lines q)[Mk]!))
        rw [hk']
        exact hf5
      · rw [hi4, hk1, hsz, hk]; simp
  · have : i.val = n.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [← hn, ← this]; exact hF
termination_by n.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- **The Miller loop**, as jam-lean's `Pairing.miller`. -/
@[step] theorem miller_spec {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) {Q : pairing.G2}
    {q : JamCrypto.Pairing.G2} (hq : G2Repr Q q) :
    pairing.miller A Q ⦃ r => Fq12Repr r (JamCrypto.Pairing.miller a q) ⦄ := by
  unfold pairing.miller
  rw [miller_eq, ← ha.2.2, ← hq.2.2]
  split
  · rename_i h; simp only [h, Bool.true_or, ↓reduceIte]; exact fq12_one_spec
  · rename_i h
    split
    · rename_i h'; simp only [h', Bool.or_true, ↓reduceIte]; exact fq12_one_spec
    · rename_i h'
      simp only [h, h', Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      step with lines_spec hq as ⟨ls, hls⟩
      step with fq12_one_spec as ⟨one, hone⟩
      step with log2_bls_x_spec as ⟨n, hn⟩
      have ha' : AffRepr ⟨A.x, A.y, false⟩ a := ⟨ha.1, ha.2.1, by rw [← ha.2.2]; simpa using h⟩
      step with miller_loop_spec (X := A.x) (Y := A.y) (B := false) ha' q ls hls one 0#usize n 0#usize hn
        (by simp) hone rfl as ⟨f1, hf1⟩
      exact fq12_conj_spec hf1

/-- A Rust (G1, G2) pair represents jam-lean's. -/
def PairRepr (P : g1.Aff × pairing.G2) (p : JamCrypto.G1.Aff × JamCrypto.Pairing.G2) : Prop :=
  AffRepr P.1 p.1 ∧ G2Repr P.2 p.2

/-- The product of the Miller loops over the pairs. -/
abbrev millerProd (ps : List (JamCrypto.G1.Aff × JamCrypto.Pairing.G2)) : JamCrypto.Pairing.Fq12 :=
  ps.foldl (fun acc pq => acc.mul (JamCrypto.Pairing.miller pq.1 pq.2)) JamCrypto.Pairing.Fq12.one

theorem pairing_check_loop_spec (pairs : Slice (g1.Aff × pairing.G2))
    (ps : List (JamCrypto.G1.Aff × JamCrypto.Pairing.G2)) (hps : List.Forall₂ PairRepr pairs.val ps)
    (acc : fq12.Fq12) (i : Usize) (hi : i.val ≤ pairs.length)
    (hacc : Fq12Repr acc (millerProd (ps.take i.val))) :
    pairing.pairing_check_loop pairs acc i ⦃ r => Fq12Repr r (millerProd ps) ⦄ := by
  unfold pairing.pairing_check_loop
  have hlen : pairs.val.length = ps.length := hps.length_eq
  simp only
  split
  · have hil : i.val < pairs.val.length := by scalar_tac
    step as ⟨A, Q, hpq⟩
    have hpr : PairRepr (A, Q) ps[i.val] := by
      have := hps.get hil (by rw [← hlen]; exact hil)
      simp at this; rw [← hpq] at this; exact this
    step with miller_spec hpr.1 hpr.2 as ⟨f, hf⟩
    step with fq12_mul_spec hacc hf as ⟨acc1, hacc1⟩
    step as ⟨i2, hi2⟩
    apply pairing_check_loop_spec pairs ps hps acc1 i2 (by scalar_tac)
    rw [hi2, List.take_add_one, List.getElem?_eq_getElem (by rw [← hlen]; exact hil)]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hacc1
  · have : i.val = pairs.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [this, Slice.length, hlen, List.take_length] at hacc; exact hacc
termination_by pairs.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- **The pairing check** $\prod_i e(P_i, Q_i) = 1$, as jam-lean's `Pairing.pairingCheck`. -/
@[step] theorem pairing_check_spec (pairs : Slice (g1.Aff × pairing.G2))
    (ps : List (JamCrypto.G1.Aff × JamCrypto.Pairing.G2)) (hps : List.Forall₂ PairRepr pairs.val ps) :
    pairing.pairing_check pairs ⦃ b => b = JamCrypto.Pairing.pairingCheck ps ⦄ := by
  unfold pairing.pairing_check
  rw [pairingCheck_eq]
  step with fq12_one_spec as ⟨one, hone⟩
  step with pairing_check_loop_spec pairs ps hps one 0#usize (by simp) (by simpa using hone) as ⟨acc1, hacc1⟩
  step with final_exp_spec hacc1 as ⟨f, hf⟩
  exact fq12_eq_spec hf hone

end Refines.JamBls12381
