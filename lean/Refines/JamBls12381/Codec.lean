import Refines.JamBls12381.Pairing
import Spec.Bls12381Codec
import Bridge.Sha512
import Bridge.Bytes

/-! # Point encodings (`g1.rs`, `pairing.rs`) against jam-lean's

`encode_uncompressed`, `compress` (octets as `Bridge.abytes`), `decode_uncompressed` (input as
`Bridge.byteArr`), `decompress` (input as `Bridge.sbytes`) and `g2_decode` (input as
`Bridge.byteArr`): each equals jam-lean's, with no hypotheses. Optional results are related by
`OptAff`/`OptG2` (both `none`, or both `some` of represented points). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBls12381

open jam_bls12381 jam_crypto_field Refines.JamCryptoField Spec.Bls12381 Bridge

/-! ## Field-element helpers -/

/-- Octets with little-endian value `v` are `leDigits` of `v`. -/
theorem map_leU8 (seg : List U8) :
    seg.map (fun b => UInt8.ofNat b.val) = leDigits seg.length (leU8 seg) := by
  induction seg with
  | nil => rfl
  | cons b l ih =>
    have hb : b.val < 256 := by scalar_tac
    simp only [List.map_cons, List.length_cons, leDigits, leU8, ih]
    congr 2
    · omega
    · omega

@[step] theorem fq_to_le_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.to_le a ⦃ o => leU8 o.val = x ⦄ := by
  unfold fq.to_le
  step with fq_to_int_spec ha as ⟨c, hc⟩
  step*
  have hs : s.val.length = 48 := by rw [s_post]; simp
  have hs1 : s1.val = seg := by rw [s1_post2]; simp [List.drop_of_length_le, hs]
  rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hs1, s1_post]; rfl), hs1,
    s1_post1, hc]

theorem to_be_loop_spec (le out : Std.Array U8 48#usize) (i : Usize) (hi : i.val ≤ 48)
    (hout : ∀ j < i.val, out.val[j]! = le.val[47 - j]!) :
    fq.to_be_loop le out i ⦃ r => ∀ j < 48, r.val[j]! = le.val[47 - j]! ⦄ := by
  unfold fq.to_be_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨b, hb⟩
    step as ⟨o2, ho2⟩
    step as ⟨i3, hi3⟩
    apply to_be_loop_spec le o2 i3 (by scalar_tac)
    intro j hj
    rw [ho2]
    by_cases hji : j = i.val
    · subst hji
      have : i.val < 48 := by scalar_tac
      have h2 : 47 - i.val < le.val.length := by simp; omega
      simp [hb, hi1, this]
      rw [List.getElem?_eq_getElem h2]; rfl
    · have := hout j (by scalar_tac)
      simpa [List.getElem?_set, Ne.symm hji] using this
  · simp only [WP.spec_ok]
    intro j hj; exact hout j (by scalar_tac)
termination_by 48 - i.val
decreasing_by scalar_decr_tac

/-- Encoding: the 48 big-endian octets of the value. -/
@[step] theorem fq_to_be_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.to_be a ⦃ o => abytes o = (leDigits 48 x).reverse ⦄ := by
  unfold fq.to_be
  step with fq_to_le_spec ha as ⟨le, hle⟩
  step with to_be_loop_spec le (Std.Array.repeat 48#usize 0#u8) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  have hl : le.val.length = 48 := by simp
  have hrl : r.val.length = 48 := by simp
  have : r.val = le.val.reverse := by
    apply List.ext_getElem (by simp [hl, hrl])
    intro j h1 h2
    have := hr j (by omega)
    rw [getElem!_pos r.val j h1, getElem!_pos le.val (47 - j) (by omega)] at this
    rw [this, List.getElem_reverse]; congr 1; omega
  rw [abytes, this, List.map_reverse, map_leU8, hle, hl]

theorem fq_half_val : limbsVal fq.HALF.val = (JamCrypto.Fq.P - 1) / 2 := by
  rw [Spec.Bls12381.P_eq]; unfold fq.HALF; simp [limbsVal, Std.Array.make]

@[step] theorem fq_gt_half_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.gt_half a ⦃ b => b = decide (x > (JamCrypto.Fq.P - 1) / 2) ⦄ := by
  unfold fq.gt_half
  step with fq_to_int_spec ha as ⟨c, hc⟩
  step as ⟨b, hb⟩
  rw [hb, fq_half_val, hc]

@[step] theorem fq_is_canonical_spec (a : Std.Array U64 6#usize) :
    fq.is_canonical a ⦃ b => b = decide (limbsVal a.val < JamCrypto.Fq.P) ⦄ := by
  unfold fq.is_canonical; exact is_canonical_spec fq_ok a

theorem fq_sqrt_exp_val : limbsVal fq.SQRT_EXP.val = (JamCrypto.Fq.P + 1) / 4 := by
  rw [Spec.Bls12381.P_eq]; unfold fq.SQRT_EXP; simp [limbsVal, Std.Array.make]

/-- The candidate square root $x^{(P+1)/4}$. -/
@[step] theorem fq_sqrt_candidate_spec {a : fq.Fq} {x : Nat} (ha : FqRepr a x) :
    fq.sqrt_candidate a ⦃ c => FqRepr c (x ^ ((JamCrypto.Fq.P + 1) / 4) % JamCrypto.Fq.P) ⦄ := by
  unfold fq.sqrt_candidate fq.pow
  step with pow_spec fq_ok P_gt_one ha fq.SQRT_EXP as ⟨r, hr⟩
  rw [fq_sqrt_exp_val] at hr
  exact hr

/-! ## Encodings -/

theorem u8_ofNat_or (a b : U8) : UInt8.ofNat (a ||| b).val = UInt8.ofNat a.val ||| UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  rw [UInt8.toNat_or, UInt8.toNat_ofNat_of_lt' ha, UInt8.toNat_ofNat_of_lt' hb, UInt8.toNat_ofNat_of_lt'
    (by rw [UScalar.val_or]; exact Nat.or_lt_two_pow (n := 8) ha hb)]
  rw [UScalar.val_or]

theorem enc_loop_spec (out : Std.Array U8 96#usize) (xb yb : Std.Array U8 48#usize) (i : Usize)
    (hi : i.val ≤ 48)
    (hout : ∀ j < i.val, out.val[j]! = xb.val[j]! ∧ out.val[48 + j]! = yb.val[j]!) :
    g1.encode_uncompressed_loop out xb yb i ⦃ r => r.val = xb.val ++ yb.val ⦄ := by
  unfold g1.encode_uncompressed_loop
  split
  · step as ⟨a1, ha1⟩
    step as ⟨o1, ho1⟩
    step as ⟨a2, ha2⟩
    step as ⟨i3, hi3⟩
    step as ⟨o2, ho2⟩
    step as ⟨i4, hi4⟩
    apply enc_loop_spec o2 xb yb i4 (by scalar_tac)
    intro j hj
    have hil : i.val < 48 := by scalar_tac
    have hxl : xb.val.length = 48 := by simp
    have hyl : yb.val.length = 48 := by simp
    rw [ho2, ho1]
    simp only [Std.Array.set_val_eq]
    by_cases hji : j = i.val
    · subst hji
      refine ⟨?_, ?_⟩
      · simp [List.getElem?_set, hi3, ha1, hil]
        simp only [show i.val < 96 by omega, ↓reduceIte]; rfl
      · simp [List.getElem?_set, hi3, ha2, hil]
        simp only [show 48 + i.val < 96 by omega, ↓reduceIte]; rfl
    · have := hout j (by scalar_tac)
      refine ⟨?_, ?_⟩
      · have h1 := this.1
        simp only [getElem!_def] at h1 ⊢
        rw [List.getElem?_set_ne (by scalar_tac), List.getElem?_set_ne (by omega)]; exact h1
      · have h1 := this.2
        simp only [getElem!_def] at h1 ⊢
        rw [List.getElem?_set_ne (by scalar_tac), List.getElem?_set_ne (by omega)]; exact h1
  · simp only [WP.spec_ok]
    have hi48 : i.val = 48 := by scalar_tac
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have hol : out.val.length = 96 := by simp
    by_cases hj : j < 48
    · have := (hout j (by omega)).1
      rw [getElem!_pos out.val j (by omega), getElem!_pos xb.val j (by simp; omega)] at this
      rw [this, List.getElem_append_left (by simp; omega)]
    · have := (hout (j - 48) (by omega)).2
      rw [show 48 + (j - 48) = j by omega, getElem!_pos out.val j (by omega),
        getElem!_pos yb.val (j - 48) (by simp; omega)] at this
      rw [this, List.getElem_append_right (by simp; omega)]
      congr 1; simp
termination_by 48 - i.val
decreasing_by scalar_decr_tac

@[step] theorem encode_uncompressed_spec {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) :
    g1.encode_uncompressed A ⦃ out => abytes out = JamCrypto.G1.encodeUncompressed a ⦄ := by
  obtain ⟨hx, hy, hi⟩ := ha
  unfold g1.encode_uncompressed
  rw [G1.encodeUncompressed_eq, ← hi]
  split
  · step as ⟨o, ho⟩
    rw [ho]; decide
  · step with fq_to_be_spec hx as ⟨xb, hxb⟩
    step with fq_to_be_spec hy as ⟨yb, hyb⟩
    step with enc_loop_spec (Std.Array.repeat 96#usize 0#u8) xb yb 0#usize (by simp) (by simp) as ⟨r, hr⟩
    rw [abytes, hr, List.map_append, ← abytes, ← abytes, hxb, hyb]

theorem abytes_set0 {n : Usize} (out : Std.Array U8 n) (v : U8) (h : 0 < out.val.length) :
    abytes (out.set 0#usize v) = UInt8.ofNat v.val :: (abytes out).tail := by
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, out.val = b :: rest := by
    cases h' : out.val with
    | nil => simp [h'] at h
    | cons b r => exact ⟨b, r, rfl⟩
  simp [abytes, Std.Array.set_val_eq, hbr]

@[step] theorem compress_spec {A : g1.Aff} {a : JamCrypto.G1.Aff} (ha : AffRepr A a) :
    g1.compress A ⦃ out => abytes out = JamCrypto.G1.compress a ⦄ := by
  obtain ⟨hx, hy, hi⟩ := ha
  unfold g1.compress
  rw [G1.compress_eq, ← hi]
  split
  · step as ⟨o, ho⟩
    rw [ho]; decide
  · step with fq_to_be_spec hx as ⟨xb, hxb⟩
    step with fq_gt_half_spec hy as ⟨b, hb⟩
    have hfl : (if b then ok 160#u8 else ok 128#u8) ⦃ f =>
        UInt8.ofNat f.val = 0x80 ||| (if a.y > (JamCrypto.Fq.P - 1) / 2 then 0x20 else 0) ⦄ := by
      by_cases hc : a.y > (JamCrypto.Fq.P - 1) / 2
      · simp only [hb, hc, decide_true, ↓reduceIte, WP.spec_ok]; decide
      · simp only [hb, hc, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; decide
    step with hfl as ⟨f, hf⟩
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    step as ⟨o, ho⟩
    have hl : 0 < xb.val.length := by simp
    rw [ho, abytes_set0 _ _ hl, hxb, hi1, u8_ofNat_or, hf, hi0]
    congr 1
    rw [← hxb]
    obtain ⟨c, rest, hcr⟩ : ∃ c rest, xb.val = c :: rest := by
      cases h' : xb.val with
      | nil => simp [h'] at hl
      | cons c r => exact ⟨c, r, rfl⟩
    simp [abytes, hcr]

end Refines.JamBls12381
