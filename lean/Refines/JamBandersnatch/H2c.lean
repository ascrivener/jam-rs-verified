import Refines.JamBandersnatch.Transcript

/-! # Hash to curve (`crates/jam-bandersnatch/src/h2c.rs`) -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_crypto_field (Sha512)
open jam_bandersnatch Refines.JamCryptoField Bridge
open JamCrypto (Point)
open JamCrypto.Bandersnatch (q r curve montB montAoverB oneOverB2)

theorem MONT_B_repr : FrRepr h2c.MONT_B montB := by
  unfold h2c.MONT_B; apply frRepr_const <;>
    simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.montB_eq, limbsVal, Std.Array.make]

theorem MONT_A_OVER_B_repr : FrRepr h2c.MONT_A_OVER_B montAoverB := by
  unfold h2c.MONT_A_OVER_B; apply frRepr_const <;>
    simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.montAoverB_eq, limbsVal, Std.Array.make]

theorem ONE_OVER_B2_repr : FrRepr h2c.ONE_OVER_B2 oneOverB2 := by
  unfold h2c.ONE_OVER_B2; apply frRepr_const <;>
    simp [Spec.Bandersnatch.q_eq, Spec.Bandersnatch.oneOverB2_eq, limbsVal, Std.Array.make]

theorem ELL2_Z_repr : FrRepr h2c.ELL2_Z 5 := by
  unfold h2c.ELL2_Z; apply frRepr_const <;> simp [Spec.Bandersnatch.q_eq, limbsVal, Std.Array.make]

open Spec.Bandersnatch (ell2Den ell2X1 ell2G ell2Odd ell2X ell2Y ell2Pt ell2With)

/-- $g(x) = x^3 + j x^2 + x / B^2$ (`Spec.Bandersnatch.ell2G`). -/
@[step] theorem ell2_g_spec {a : jam_crypto_field.fr.Fr} {x : Nat} (ha : FrRepr a x) :
    h2c.ell2_g a ⦃ c => FrRepr c (ell2G x) ⦄ := by
  unfold h2c.ell2_g ell2G
  step with fr_sq_spec ha as ⟨x2, hx2⟩
  step with fr_mul_spec hx2 ha as ⟨f, hf⟩
  step with fr_mul_spec MONT_A_OVER_B_repr hx2 as ⟨f1, hf1⟩
  step with fr_add_spec hf hf1 as ⟨f2, hf2⟩
  step with fr_mul_spec ha ONE_OVER_B2_repr as ⟨f3, hf3⟩
  step with fr_add_spec hf2 hf3 as ⟨c, hc⟩
  convert hc using 1
  apply mod_eq_of_zmod
  push_cast [ZMod.natCast_mod]
  ring

theorem ret_ok {α : Type} {P : α → Prop} {x : α} (h : P x) : (ok x : Result α) ⦃ y => P y ⦄ := by
  simpa [WP.spec_ok] using h

/-- The tail of Elligator 2 (from $y_0$ to the point) computes `ell2Pt`. -/
theorem ell2_tail (inv : Nat → Nat)
    (hinv : ∀ a v, FrRepr a v → jam_crypto_field.fr.inv a ⦃ c => FrRepr c (inv v) ⦄)
    (x y f : jam_crypto_field.fr.Fr) (XV YV : Nat) (hx : FrRepr x XV) (hy : FrRepr y YV)
    (hf : FrRepr f 1) :
    (do
      let s ← jam_crypto_field.fr.mul x h2c.MONT_B
      let t ← jam_crypto_field.fr.mul y h2c.MONT_B
      let tv1 ← jam_crypto_field.fr.add s f
      let tv2 ← jam_crypto_field.fr.mul tv1 t
      let b2 ← jam_crypto_field.fr.is_zero tv2
      if b2 then do
        let f7 ← jam_crypto_field.fr.zero
        let p ← edwards.of_affine f7 f
        ok (some p)
      else do
        let inv ← jam_crypto_field.fr.inv tv2
        let f7 ← jam_crypto_field.fr.mul inv tv1
        let ex ← jam_crypto_field.fr.mul f7 s
        let f8 ← jam_crypto_field.fr.mul inv t
        let f9 ← jam_crypto_field.fr.sub s f
        let ey ← jam_crypto_field.fr.mul f8 f9
        let p ← edwards.of_affine ex ey
        ok (some p)) ⦃ o => OptPt o (ell2Pt inv (XV * montB % q) (YV * montB % q)) ⦄ := by
  unfold ell2Pt
  step with fr_mul_spec hx MONT_B_repr as ⟨s, hs⟩
  step with fr_mul_spec hy MONT_B_repr as ⟨t, ht⟩
  step with fr_add_spec hs hf as ⟨tv1, htv1⟩
  step with fr_mul_spec htv1 ht as ⟨tv2, htv2⟩
  step with fr_is_zero_spec htv2 as ⟨b2, hb2⟩
  generalize hS : XV * montB % q = SV at hs
  generalize hT : YV * montB % q = TV at ht
  rw [← hS, ← hT] at *
  subst hb2
  by_cases hz : (XV * montB % q + 1) % q * (YV * montB % q) % q = 0
  · simp only [hz, decide_true, ↓reduceIte, beq_self_eq_true]
    step with fr_zero_spec as ⟨z0, hz0⟩
    step with of_affine_spec hz0 hf as ⟨P, hP⟩
    exact hP
  · have hz' : ((XV * montB % q + 1) % q * (YV * montB % q) % q == 0) = false := by simpa using hz
    simp only [hz, decide_false, ↓reduceIte, Bool.false_eq_true, hz']
    step with hinv _ _ htv2 as ⟨iv, hiv⟩
    step with fr_mul_spec hiv htv1 as ⟨f7, hf7⟩
    step with fr_mul_spec hf7 hs as ⟨ex, hex⟩
    step with fr_mul_spec hiv ht as ⟨f8, hf8⟩
    step with fr_sub_spec hs hf as ⟨f9, hf9⟩
    step with fr_mul_spec hf8 hf9 as ⟨ey, hey⟩
    step with of_affine_spec hex hey as ⟨P, hP⟩
    exact hP

theorem ell2With_none (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat) (u : Nat)
    (h : sq (ell2G (ell2X isSq inv u)) = none) : ell2With sq isSq inv u = none := by
  unfold ell2With; rw [h, Option.bind_none]

theorem ell2With_some (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat) (u y0 : Nat)
    (h : sq (ell2G (ell2X isSq inv u)) = some y0) : ell2With sq isSq inv u =
      ell2Pt inv (ell2X isSq inv u * montB % q) (ell2Y (ell2Odd isSq inv u) y0 * montB % q) := by
  unfold ell2With; rw [h, Option.bind_some]

theorem optPt_none : OptPt none none := trivial

/-- The Rust Elligator 2 computes `ell2With` for any functions the field operations compute. -/
theorem elligator2_generic (sq : Nat → Option Nat) (isSq : Nat → Bool) (inv : Nat → Nat)
    (hsq : ∀ a v, FrRepr a v → jam_crypto_field.fr.sqrt a ⦃ o => OptFr o (sq v) ⦄)
    (hisSq : ∀ a v, FrRepr a v → jam_crypto_field.fr.is_square a ⦃ b => b = isSq v ⦄)
    (hinv : ∀ a v, FrRepr a v → jam_crypto_field.fr.inv a ⦃ c => FrRepr c (inv v) ⦄)
    {a : jam_crypto_field.fr.Fr} {u : Nat} (ha : FrRepr a u) :
    h2c.elligator2 a ⦃ o => OptPt o (ell2With sq isSq inv u) ⦄ := by
  unfold h2c.elligator2
  step with fr_one_spec as ⟨f, hf⟩
  step with fr_sq_spec ha as ⟨f1, hf1⟩
  step with fr_mul_spec ELL2_Z_repr hf1 as ⟨f2, hf2⟩
  step with fr_add_spec hf hf2 as ⟨den1, hden1⟩
  have hden1' : FrRepr den1 (ell2Den u) := by
    unfold ell2Den; convert hden1 using 1; rw [Nat.add_mod_mod]
  step with fr_is_zero_spec hden1' as ⟨b, hb⟩
  have hden : (if b = true then ok f else ok den1) ⦃ den =>
      FrRepr den (if (ell2Den u == 0) = true then 1 else ell2Den u) ⦄ := by
    by_cases hD : ell2Den u = 0
    · simp only [hb, hD, decide_true, ↓reduceIte, beq_self_eq_true]; exact ret_ok hf
    · have : (ell2Den u == 0) = false := by simpa using hD
      simp only [hb, hD, decide_false, ↓reduceIte, Bool.false_eq_true, this]; exact ret_ok hden1'
  step with hden as ⟨den, hden_r⟩
  step with hinv _ _ hden_r as ⟨f3, hf3⟩
  step with fr_mul_spec MONT_A_OVER_B_repr hf3 as ⟨f4, hf4⟩
  step with fr_neg_spec hf4 as ⟨x1, hx1⟩
  have hx1' : FrRepr x1 (ell2X1 inv u) := hx1
  step with ell2_g_spec hx1' as ⟨gx1, hgx1⟩
  step with fr_neg_spec hx1' as ⟨f5, hf5⟩
  step with fr_sub_spec hf5 MONT_A_OVER_B_repr as ⟨x2, hx2⟩
  step with hisSq _ _ hgx1 as ⟨odd, hodd⟩
  have hodd' : odd = ell2Odd isSq inv u := hodd
  have hx : (if odd = true then ok x1 else ok x2) ⦃ x => FrRepr x (ell2X isSq inv u) ⦄ := by
    unfold ell2X
    rw [← hodd']
    by_cases ho : odd = true
    · simp only [ho, ↓reduceIte]; exact ret_ok hx1'
    · simp only [ho, ↓reduceIte, Bool.false_eq_true]; exact ret_ok hx2
  step with hx as ⟨x, hx_r⟩
  step with ell2_g_spec hx_r as ⟨f6, hf6⟩
  step with hsq _ _ hf6 as ⟨o, ho⟩
  cases hsv : sq (ell2G (ell2X isSq inv u)) with
  | none =>
    rw [ell2With_none sq isSq inv u hsv]
    rw [hsv] at ho
    cases o with
    | none => exact ret_ok optPt_none
    | some _ => exact absurd ho id
  | some y0v =>
    rw [ell2With_some sq isSq inv u y0v hsv]
    rw [hsv] at ho
    cases o with
    | none => exact absurd ho id
    | some y0 =>
      step with fr_is_odd_spec ho as ⟨b1, hb1⟩
      have hy : (if (b1 != odd) = true then jam_crypto_field.fr.neg y0 else ok y0) ⦃ y =>
          FrRepr y (ell2Y (ell2Odd isSq inv u) y0v) ⦄ := by
        unfold ell2Y
        rw [← hodd']
        have e : (b1 != odd) = ((y0v % 2 == 1) != odd) := by rw [hb1]; congr 1
        rw [e]
        by_cases hc : ((y0v % 2 == 1) != odd) = true
        · simp only [hc, ↓reduceIte]; exact fr_neg_spec ho
        · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact ret_ok ho
      step with hy as ⟨y, hy_r⟩
      exact ell2_tail inv hinv x y f _ _ hx_r hy_r hf

/-- **Elligator 2**: jam-lean's `Bandersnatch.elligator2`. -/
@[step] theorem elligator2_spec {a : jam_crypto_field.fr.Fr} {u : Nat} (ha : FrRepr a u) :
    h2c.elligator2 a ⦃ o => OptPt o (JamCrypto.Bandersnatch.elligator2 u) ⦄ := by
  rw [Spec.Bandersnatch.elligator2_eq]
  exact elligator2_generic _ _ _ (fun _ _ h => fr_sqrt_spec h) (fun _ _ h => fr_is_square_spec h)
    (fun _ _ h => fr_inv_spec h) ha

/-! ## Field elements from 48 octets -/

theorem modulus_spec : jam_crypto_field.fr.modulus ⦃ p => limbsVal p.val = q ⦄ := by
  unfold jam_crypto_field.fr.modulus
  simp only [WP.spec_ok]
  exact fr_ok.hp

theorem be48_loop_spec (lo : Std.Array U64 4#usize) (k : I32) (hk0 : 0 ≤ k.val) (hk : k.val ≤ 2)
    (hlo : limbsVal lo.val < (3 - k.val.toNat) * q) :
    h2c.field_from_be48_loop lo k ⦃ r => limbsVal r.val = limbsVal lo.val % q ⦄ := by
  unfold h2c.field_from_be48_loop
  split
  · have hk2 : k.val < 2 := by scalar_tac
    step with modulus_spec as ⟨p, hp⟩
    step as ⟨b, hb⟩
    rw [hp] at hb
    by_cases hlt : limbsVal lo.val < q
    · simp only [hb, hlt, decide_true, ↓reduceIte]
      step as ⟨k1, hk1⟩
      step with be48_loop_spec lo k1 (by scalar_tac) (by scalar_tac)
        (by have : (3 - k1.val.toNat) * q ≥ q := by
              have : 1 ≤ 3 - k1.val.toNat := by scalar_tac
              nlinarith
            omega) as ⟨r, hr⟩
      rw [hr]
    · simp only [hb, hlt, decide_false, ↓reduceIte, Bool.false_eq_true]
      step as ⟨dw, hd, hw⟩
      have hw0 : dw.2.val = 0 := by
        have hb := sub_n_borrow (a := lo) (b := p) (d := dw.1) hd hw
        rw [hp] at hb
        rcases Nat.lt_or_ge dw.2.val 1 with h | h
        · omega
        · exact absurd (hb.mp (by omega)) hlt
      rw [hp, hw0, Nat.mul_zero, Nat.add_zero] at hd
      obtain ⟨d, w⟩ := dw
      simp only at hd ⊢
      step as ⟨k1, hk1⟩
      have hk1' : k1.val.toNat = k.val.toNat + 1 := by scalar_tac
      step with be48_loop_spec d k1 (by scalar_tac) (by scalar_tac)
        (by rw [hk1']
            have : (3 - k.val.toNat) * q = (3 - (k.val.toNat + 1)) * q + q := by
              rw [show 3 - k.val.toNat = (3 - (k.val.toNat + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega) as ⟨r, hr⟩
      rw [hr, ← hd, Nat.add_mod_right]
  · have hk2 : k.val = 2 := by scalar_tac
    simp only [WP.spec_ok]
    have : (3 - k.val.toNat) = 1 := by rw [hk2]; rfl
    rw [this, Nat.one_mul] at hlo
    rw [Nat.mod_eq_of_lt hlo]
termination_by 2 - k.val.toNat
decreasing_by all_goals (simp at *; omega)

theorem TWO_256_repr : FrRepr h2c.TWO_256 (2 ^ 256 % q) := by
  unfold h2c.TWO_256; apply frRepr_const <;> simp [Spec.Bandersnatch.q_eq, limbsVal, Std.Array.make]

theorem q_big : 2 ^ 256 < 3 * q := by rw [Spec.Bandersnatch.q_eq]; norm_num

/-- The field element of the 48 big-endian octets at `off`, reduced mod $q$ (hash_to_field). -/
@[step] theorem field_from_be48_spec (bs : Slice U8) (off : Usize) (hb : off.val + 48 ≤ bs.length) :
    h2c.field_from_be48 bs off ⦃ c => FrRepr c (beU8 ((bs.val.drop off.val).take 48) % q) ⦄ := by
  unfold h2c.field_from_be48
  step with limbs_from_be_spec 2#usize bs off (by simp; scalar_tac) as ⟨hi2, hhi2⟩
  step as ⟨i, hi⟩
  step with limbs_from_be_spec 4#usize bs i (by simp; scalar_tac) as ⟨lo, hlo⟩
  step with be48_loop_spec lo 0#i32 (by simp) (by simp)
    (by have := limbsVal_lt lo.val; simp at this ⊢; have := q_big; omega) as ⟨lo1, hlo1⟩
  step as ⟨h0, hh0⟩
  step as ⟨h1, hh1⟩
  have hhv : limbsVal (Std.Array.make 4#usize [h0, h1, 0#u64, 0#u64]).val = limbsVal hi2.val := by
    have e2 := limbsVal_drop hi2.val 0 (by simp)
    have e3 := limbsVal_drop hi2.val 1 (by simp)
    simp only [List.drop_zero, Nat.zero_add] at e2 e3
    have h4 : hi2.val.drop 2 = [] := by simp
    rw [h4, limbsVal_nil, Nat.mul_zero, Nat.add_zero, List.drop_one] at e3
    rw [e2, List.drop_one, e3]
    simp [Std.Array.make, limbsVal, hh0, hh1]
  have hhlt : limbsVal hi2.val < q := by
    have := limbsVal_lt hi2.val; simp at this; rw [Spec.Bandersnatch.q_eq]; omega
  step with fr_from_int_spec _ (by rw [hhv]; exact hhlt) as ⟨hi', hhi'⟩
  step with fr_from_int_spec lo1 (by rw [hlo1]; exact Nat.mod_lt _ q_pos) as ⟨f, hf⟩
  step with fr_mul_spec hhi' TWO_256_repr as ⟨f1, hf1⟩
  step with fr_add_spec hf hf1 as ⟨c, hc⟩
  convert hc using 1
  rw [hlo1, hhv, hhi2, hlo, hi]
  have e : (bs.val.drop off.val).take 48 = (bs.val.drop off.val).take 16 ++ (bs.val.drop (off.val + 16)).take 32 := by
    rw [show 48 = 16 + 32 by rfl, List.take_add, List.drop_drop]
  rw [e, beU8_append]
  have hl : ((bs.val.drop (off.val + 16)).take 32).length = 32 := by simp; scalar_tac
  rw [hl]
  apply mod_eq_of_zmod
  push_cast [ZMod.natCast_mod]
  ring

/-! ## expand_message_xmd -/

theorem u8_xor (a b : U8) : UInt8.ofNat (a ^^^ b).val = UInt8.ofNat a.val ^^^ UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  rw [UScalar.val_xor, UInt8.toNat_xor, UInt8.toNat_ofNat_of_lt' ha, UInt8.toNat_ofNat_of_lt' hb,
    UInt8.toNat_ofNat_of_lt' (Nat.xor_lt_two_pow (n := 8) ha hb)]

theorem zeros_loop_spec (zpad : Usize) (m0 : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ zpad.val) (hlen : m0.length + (zpad.val - i.val) ≤ Usize.max) :
    h2c.expand_message_xmd_loop0 zpad m0 i ⦃ r => r.val = m0.val ++ List.replicate (zpad.val - i.val) 0#u8 ⦄ := by
  unfold h2c.expand_message_xmd_loop0
  split
  · step as ⟨m1, hm1⟩
    step as ⟨i1, hi1⟩
    step with zeros_loop_spec zpad m1 i1 (by scalar_tac) (by simp [hm1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hm1, show zpad.val - i.val = (zpad.val - i1.val) + 1 by scalar_tac, List.replicate_succ]
    simp
  · simp only [WP.spec_ok]
    rw [show zpad.val - i.val = 0 by scalar_tac]; simp
termination_by zpad.val - i.val
decreasing_by scalar_decr_tac

theorem xor_loop_spec (b0 prev : Std.Array U8 64#usize) (mk : alloc.vec.Vec U8) (j : Usize)
    (hj : j.val ≤ 64) (hlen : mk.length + (64 - j.val) ≤ Usize.max) :
    h2c.expand_message_xmd_loop1_loop0 b0 prev mk j ⦃ r =>
      toBytes r.val = toBytes mk.val ++
        (((toBytes b0.val).zip (toBytes prev.val)).map (fun x => x.1 ^^^ x.2)).drop j.val ∧
      r.length = mk.length + (64 - j.val) ⦄ := by
  unfold h2c.expand_message_xmd_loop1_loop0
  split
  · have hj64 : j.val < 64 := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨mk1, hmk1⟩
    step as ⟨j1, hj1⟩
    step with xor_loop_spec b0 prev mk1 j1 (by scalar_tac) (by simp [hmk1]; scalar_tac) as ⟨r, hr, hrl⟩
    have hl1 : mk1.length = mk.length + 1 := by simp [hmk1]
    refine ⟨?_, by rw [hrl, hl1]; scalar_tac⟩
    rw [hr, hmk1, hj1]
    have hl : (((toBytes b0.val).zip (toBytes prev.val)).map (fun x => x.1 ^^^ x.2)).length = 64 := by simp
    rw [List.drop_eq_getElem_cons (show j.val < _ by rw [hl]; exact hj64) (l := ((toBytes b0.val).zip (toBytes prev.val)).map (fun x => x.1 ^^^ x.2))]
    simp [toBytes, hz, hx, hy]
  · have : j.val = 64 := by scalar_tac
    simp [this, List.drop_of_length_le]
termination_by 64 - j.val
decreasing_by scalar_decr_tac

theorem take_loop2_spec (len : Usize) (out res : alloc.vec.Vec U8) (j : Usize)
    (hj : j.val ≤ len.val) (hlen : res.length + (len.val - j.val) ≤ Usize.max) :
    h2c.expand_message_xmd_loop2 len out res j ⦃ r =>
      r.val = res.val ++ (out.val.drop j.val).take (len.val - j.val) ⦄ := by
  unfold h2c.expand_message_xmd_loop2
  split
  · simp only
    split
    · step as ⟨b, hb⟩
      step as ⟨res1, hres1⟩
      step as ⟨j1, hj1⟩
      step with take_loop2_spec len out res1 j1 (by scalar_tac) (by simp [hres1]; scalar_tac) as ⟨r, hr⟩
      rw [hr, hres1, hj1, List.drop_eq_getElem_cons (show j.val < out.val.length by scalar_tac),
        show len.val - j.val = (len.val - (j.val + 1)) + 1 by scalar_tac, List.take_succ_cons]
      simp [hb]
    · have : out.val.length ≤ j.val := by scalar_tac
      simp [List.drop_of_length_le this]
  · have : len.val - j.val = 0 := by scalar_tac
    simp [this]
termination_by len.val - j.val
decreasing_by scalar_decr_tac

theorem u8_cast_mod (x : Usize) (n : Nat) (h : x.val = n % 256) :
    UInt8.ofNat (UScalar.cast .U8 x).val = UInt8.ofNat n := by
  rw [UScalar.cast_val_eq]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', h, UScalarTy.numBits]
  omega

/-- The third block and the 96-octet output, given $b_0$ and $b_1$. -/
def xmdOut (dstP b0 b1 : List UInt8) : List UInt8 :=
  (b1 ++ JAM.Sha512.hash ((b0.zip b1).map (fun x => x.1 ^^^ x.2) ++ [UInt8.ofNat 2] ++ dstP)).take 96
/-- The output given $b_0$. -/
def xmdTail (dstP b0 : List UInt8) : List UInt8 := xmdOut dstP b0 (JAM.Sha512.hash (b0 ++ [1] ++ dstP))
/-- expand_message_xmd with SHA-512, 48 zero octets of prefix and 96 output octets, `let`-free. -/
def xmd96 (dstP msg : List UInt8) : List UInt8 :=
  xmdTail dstP (JAM.Sha512.hash (List.replicate 48 0 ++ msg ++ [UInt8.ofNat (96 / 256), UInt8.ofNat 96, 0] ++ dstP))

theorem expandMessage_xmd96 (msg : List UInt8) :
    JamCrypto.Bandersnatch.Thin.expandMessage msg .vectors =
      xmd96 (JamCrypto.Bandersnatch.Thin.dst ++ [UInt8.ofNat JamCrypto.Bandersnatch.Thin.dst.length]) msg := by
  rw [Spec.Bandersnatch.expandMessage_eq]; rfl

theorem expand_message_xmd96_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (dst msg : Slice U8) (hl : msg.length + dst.length + 128 ≤ Usize.max) :
    h2c.expand_message_xmd inst h2c.Z_PAD dst msg 96#usize ⦃ r =>
      toBytes r.val = xmd96 (toBytes dst.val ++ [UInt8.ofNat dst.length]) (toBytes msg.val) ⦄ := by
  unfold h2c.expand_message_xmd
  step with push_all_spec (alloc.vec.Vec.new U8) dst (by simp) as ⟨dp, hdp⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨dp1, hdp1⟩
  step as ⟨i3, hi3⟩
  step as ⟨ell, hell⟩
  have hzp : h2c.Z_PAD.val = 48 := by simp [h2c.Z_PAD]
  step with zeros_loop_spec h2c.Z_PAD (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp [hzp]; scalar_tac) as ⟨m0, hm0⟩
  step with push_all_spec m0 msg (by simp [hm0, hzp]; scalar_tac) as ⟨m01, hm01⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨m02, hm02⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨m03, hm03⟩
  step as ⟨m04, hm04⟩
  · simp [hm03, hm02, hm01, hm0, hzp]; scalar_tac
  have hdpl : dp1.length = dst.length + 1 := by simp [hdp1, hdp]
  have hm04l : m04.length = msg.length + 51 := by simp [hm04, hm03, hm02, hm01, hm0, hzp]
  step with push_all_spec m04 (alloc.vec.Vec.deref dp1) (by simp only [Slice.length, deref_val]; rw [← alloc.vec.Vec.length, hdpl, hm04l]; scalar_tac) as ⟨m05, hm05⟩
  step with sha512_spec hH _ as ⟨b0, hb0⟩
  step as ⟨s2, hs2⟩
  step with push_all_spec (alloc.vec.Vec.new U8) s2 (by simp [hs2]; scalar_tac) as ⟨m1, hm1⟩
  step as ⟨m11, hm11⟩
  · simp [hm1, hs2]; scalar_tac
  have hm11l : m11.length = 65 := by simp [hm11, hm1, hs2]
  step with push_all_spec m11 (alloc.vec.Vec.deref dp1) (by simp only [Slice.length, deref_val]; rw [← alloc.vec.Vec.length, hdpl, hm11l]; scalar_tac) as ⟨m12, hm12⟩
  step with sha512_spec hH _ as ⟨b1, hb1⟩
  step as ⟨s5, hs5⟩
  step with push_all_spec (alloc.vec.Vec.new U8) s5 (by simp [hs5]; scalar_tac) as ⟨out, hout⟩
  -- the loop runs once (k = 2) since ell = 2
  have hell2 : ell.val = 2 := by scalar_tac
  unfold h2c.expand_message_xmd_loop1
  step as ⟨e1, he1⟩
  split
  swap
  · scalar_tac
  step with xor_loop_spec b0 b1 (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp; scalar_tac) as ⟨mk, hmk, hmkl⟩
  step as ⟨k1, hk1⟩
  step as ⟨k2, hk2⟩
  step as ⟨mk1, hmk1⟩
  have hmk1l : mk1.length = 65 := by simp at hmkl; simp [hmk1, hmkl]
  step with push_all_spec mk1 (alloc.vec.Vec.deref dp1) (by simp only [Slice.length, deref_val]; rw [← alloc.vec.Vec.length, hdpl, hmk1l]; scalar_tac) as ⟨mk2, hmk2⟩
  step with sha512_spec hH _ as ⟨b2, hb2⟩
  step as ⟨s6, hs6⟩
  step with push_all_spec out s6 (by simp [hout, hs5, hs6]; scalar_tac) as ⟨out1, hout1⟩
  step as ⟨k3, hk3⟩
  unfold h2c.expand_message_xmd_loop1
  step as ⟨e2, he2⟩
  split
  · scalar_tac
  step with take_loop2_spec 96#usize out1 (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp; scalar_tac) as ⟨r, hr⟩
  rw [deref_val] at hb0 hb1 hb2
  have hdpB : toBytes dp1.val = toBytes dst.val ++ [UInt8.ofNat dst.length] := by
    simp only [toBytes, hdp1, hdp, List.map_append, List.map_cons, List.map_nil, hi2]
    rw [u8_cast_mod i1 dst.length (by simpa using hi1)]
    simp
  have hm05B : toBytes m05.val = List.replicate 48 0 ++ toBytes msg.val ++
      [UInt8.ofNat (96 / 256), UInt8.ofNat 96, 0] ++ (toBytes dst.val ++ [UInt8.ofNat dst.length]) := by
    rw [← hdpB]
    simp only [toBytes, hm05, deref_val, hm04, hm03, hm02, hm01, hm0, hzp, hi6, hi8, List.map_append,
      List.map_cons, List.map_nil, List.map_replicate]
    rw [u8_cast_mod i5 (96 / 256) (by simp [hi5, hi4]), u8_cast_mod i7 96 (by simp [hi7])]
    simp
  have hm12B : toBytes m12.val = toBytes b0.val ++ [1] ++ (toBytes dst.val ++ [UInt8.ofNat dst.length]) := by
    rw [← hdpB]
    simp [toBytes, hm12, hm11, hm1, hs2]
  have hmk2B : toBytes mk2.val = ((toBytes b0.val).zip (toBytes b1.val)).map (fun x => x.1 ^^^ x.2) ++
      [UInt8.ofNat 2] ++ (toBytes dst.val ++ [UInt8.ofNat dst.length]) := by
    rw [← hdpB]
    have e : toBytes mk1.val = toBytes mk.val ++ [UInt8.ofNat 2] := by
      simp only [toBytes, hmk1, List.map_append, List.map_cons, List.map_nil, hk2]
      rw [u8_cast_mod k1 2 (by simp [hk1])]
    simp only [toBytes] at hmk e ⊢
    simp only [hmk2, deref_val, List.map_append, e, hmk]
    simp
  rw [hr]
  unfold xmd96 xmdTail xmdOut
  rw [← hm05B, ← hb0, ← hm12B, ← hb1, ← hmk2B, ← hb2]
  simp [toBytes, hout1, hout, hs5, hs6, List.map_take]

theorem xmd96_length (dstP msg : List UInt8) : (xmd96 dstP msg).length = 96 := by
  unfold xmd96 xmdTail xmdOut
  simp [Spec.Sha512.hash_length]

/-! ## hash_to_curve -/

theorem beU8_toBytes (l : List U8) : beU8 l = JamCrypto.Modular.beToNat (toBytes l) := by
  rw [Spec.Bandersnatch.beToNat_eq]
  unfold beU8 toBytes
  rw [List.foldl_map]
  congr 1
  funext acc b
  have : b.val < 256 := by scalar_tac
  rw [UInt8.toNat_ofNat_of_lt' this]

/-- `hashToCurve` without `let`s, given the 96 expanded octets `u`, with Elligator 2, the cofactor
map and the validity check as parameters. -/
def htcWith (E : Nat → Option Point) (F : Point → Point → Point) (V : Point → Bool)
    (u : List UInt8) : Option Point :=
  (E (JamCrypto.Modular.beToNat (u.take 48) % q)).bind fun P0 =>
    (E (JamCrypto.Modular.beToNat (u.drop 48) % q)).bind fun P1 =>
      if V (F P0 P1) = true then some (F P0 P1) else none

theorem bind_if_unit (c : Bool) (X : Point) :
    (if c = true then some () else none).bind (fun _ => some X) = if c = true then some X else none := by
  cases c <;> rfl

theorem hashToCurve_with (data : List UInt8) :
    JamCrypto.Bandersnatch.Thin.hashToCurve data .vectors =
      htcWith JamCrypto.Bandersnatch.elligator2 (fun a b => curve.smul 4 (curve.add a b)) curve.valid
        (JamCrypto.Bandersnatch.Thin.expandMessage data .vectors) := by
  rw [Spec.Bandersnatch.hashToCurve_eq]
  unfold htcWith
  simp only [bind_if_unit]

theorem hash_to_curve_spec {H : Type} {inst : Sha512 H} (hH : Sha512Refines inst.sha512)
    (data : Slice U8) (hl : data.length + 156 ≤ Usize.max) :
    h2c.hash_to_curve inst data ⦃ o =>
      OptPt o (JamCrypto.Bandersnatch.Thin.hashToCurve (toBytes data.val) .vectors) ⦄ := by
  rw [hashToCurve_with, expandMessage_xmd96]
  unfold h2c.hash_to_curve
  step as ⟨s, hs⟩
  step with push_all_spec (alloc.vec.Vec.new U8) s (by simp [hs]; scalar_tac) as ⟨dst, hdst⟩
  step as ⟨dst1, hdst1⟩
  · simp [hdst, hs]; scalar_tac
  have hdstB : toBytes dst1.val = JamCrypto.Bandersnatch.Thin.dst := by
    rw [Spec.Bandersnatch.dst_eq, ← suite_id_bytes]
    simp [toBytes, hdst1, hdst, hs, transcript.TAG_HASH_TO_CURVE]
  have hdl : (alloc.vec.Vec.deref dst1).length = JamCrypto.Bandersnatch.Thin.dst.length := by
    rw [← hdstB]; simp [Slice.length]
  have hdl28 : JamCrypto.Bandersnatch.Thin.dst.length = 28 := by
    rw [← hdstB]; simp [hdst1, hdst, hs]
  step with expand_message_xmd96_spec hH (alloc.vec.Vec.deref dst1) data (by rw [hdl, hdl28]; scalar_tac) as ⟨u, hu⟩
  rw [deref_val, hdstB, hdl] at hu
  have hul : u.length = 96 := by
    have := congrArg List.length hu
    rw [xmd96_length] at this; simpa using this
  generalize xmd96 (JamCrypto.Bandersnatch.Thin.dst ++ [UInt8.ofNat JamCrypto.Bandersnatch.Thin.dst.length])
    (toBytes data.val) = U at hu ⊢
  step with field_from_be48_spec (alloc.vec.Vec.deref u) 0#usize (by simp [Slice.length]; scalar_tac) as ⟨f, hf⟩
  step with elligator2_spec hf as ⟨o, ho⟩
  have e0 : beU8 (((alloc.vec.Vec.deref u).val.drop 0).take 48) =
      JamCrypto.Modular.beToNat (U.take 48) := by
    rw [beU8_toBytes, ← hu]; simp [toBytes, List.map_take]
  rw [e0] at ho
  unfold htcWith
  generalize JamCrypto.Bandersnatch.elligator2 (JamCrypto.Modular.beToNat (U.take 48) % q) = E0 at ho ⊢
  cases o with
  | none =>
    cases E0 with
    | none => simp only [Option.bind_none]; exact ret_ok optPt_none
    | some _ => exact absurd ho id
  | some p0 =>
    cases E0 with
    | none => exact absurd ho id
    | some e0v =>
    rw [Option.bind_some]
    step with field_from_be48_spec (alloc.vec.Vec.deref u) 48#usize (by simp [Slice.length]; scalar_tac) as ⟨f1, hf1⟩
    step with elligator2_spec hf1 as ⟨o1, ho1⟩
    have e1 : beU8 (((alloc.vec.Vec.deref u).val.drop 48).take 48) =
        JamCrypto.Modular.beToNat (U.drop 48) := by
      rw [beU8_toBytes, ← hu]
      have : (u.val.drop 48).length = 48 := by simp; scalar_tac
      simp [toBytes, List.map_drop, List.take_of_length_le, this]
    rw [e1] at ho1
    generalize JamCrypto.Bandersnatch.elligator2 (JamCrypto.Modular.beToNat (U.drop 48) % q) = E1 at ho1 ⊢
    cases o1 with
    | none =>
      cases E1 with
      | none => rw [Option.bind_none]; exact ret_ok optPt_none
      | some _ => exact absurd ho1 id
    | some p1 =>
      cases E1 with
      | none => exact absurd ho1 id
      | some e1v =>
      rw [Option.bind_some]
      step with add_spec ho ho1 as ⟨p2, hp2⟩
      step with smul_spec _ hp2 as ⟨p3, hp3⟩
      have h4 : limbsVal (Std.Array.make 4#usize [4#u64, 0#u64, 0#u64, 0#u64]).val = 4 := by
        simp [Std.Array.make, limbsVal]
      rw [h4] at hp3
      step with valid_spec hp3 as ⟨b, hb⟩
      rw [← hb]
      cases b
      · rw [ite_eq_right_of_eq_false _ _ Bool.false_eq_true, ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
        exact ret_ok optPt_none
      · rw [ite_eq_left_of_eq_true _ _ (eq_self true), ite_eq_left_of_eq_true _ _ (eq_self true)]
        exact ret_ok hp3

end Refines.JamBandersnatch
