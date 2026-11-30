import Refines.JamBls12381.Pairing
import Spec.Bls12381Codec
import Bridge.Sha512
import Bridge.Bytes
import Bridge.Hash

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

/-! ## Decoding helpers -/

theorem byteArr_size (v : List U8) : (byteArr v).size = v.length := by
  simp [byteArr, ByteArray.size]

theorem byteArr_get (v : List U8) (i : Nat) (h : i < v.length) :
    (byteArr v).get! i = UInt8.ofNat v[i].val := by
  simp [byteArr, ByteArray.get!, h]

theorem u8_lt (b : U8) : b.val < 256 := by scalar_tac

theorem ofBE_map (l : List U8) : JamCrypto.Field.ofBE (l.map fun b => UInt8.ofNat b.val) = beU8 l := by
  rw [ofBE_eq, beU8, List.foldl_map]
  apply List.foldl_ext
  intro acc b _
  rw [UInt8.toNat_ofNat_of_lt' (u8_lt b)]; ring

theorem range_map_get (v : List U8) (s n : Nat) (h : s + n ≤ v.length) :
    (List.range' s n).map (byteArr v).get! = ((v.drop s).take n).map fun b => UInt8.ofNat b.val := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop]
  simp at h1
  rw [byteArr_get v _ (by omega)]; simp only [Nat.one_mul]

/-- A 48-octet coordinate of jam-lean's decoders, read from the Rust slice. -/
theorem be48_byteArr (bs : Slice U8) (off : Nat) (f : U8) (h : off + 48 ≤ bs.length) :
    be48 (byteArr bs.val) off (UInt8.ofNat f.val) = beU8 (f :: (bs.val.drop (off + 1)).take 47) := by
  rw [be48, range_map_get _ _ _ (by simp at h ⊢; omega), ← ofBE_map]; rfl

theorem take48 (bs : Slice U8) (off : Nat) (h : off + 48 ≤ bs.length) :
    (bs.val.drop off).take 48 = bs.val[off]! :: (bs.val.drop (off + 1)).take 47 := by
  have hl : off < bs.val.length := by simp at h ⊢; omega
  rw [getElem!_pos bs.val off hl, List.drop_eq_getElem_cons hl, List.take_succ_cons]

theorem u8_ofNat_and (a b : U8) : UInt8.ofNat (a &&& b).val = UInt8.ofNat a.val &&& UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, UInt8.toNat_ofNat_of_lt' (u8_lt a), UInt8.toNat_ofNat_of_lt' (u8_lt b),
    UInt8.toNat_ofNat_of_lt' (u8_lt _), UScalar.val_and]

theorem u8_ne_zero (a : U8) : (UInt8.ofNat a.val != 0) = (a != 0#u8) := by
  by_cases h : a.val = 0
  · have ha : a = 0#u8 := UScalar.eq_of_val_eq h
    subst ha; rfl
  · have h1 : UInt8.ofNat a.val ≠ 0 := by
      intro h'; have := congrArg UInt8.toNat h'; rw [UInt8.toNat_ofNat_of_lt' (u8_lt a)] at this
      exact h this
    have h2 : a ≠ 0#u8 := fun h' => h (by rw [h']; rfl)
    rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]

/-- The flag test of jam-lean's decoders on a Rust octet. -/
theorem flag_eq (b m : U8) : (UInt8.ofNat b.val &&& UInt8.ofNat m.val != 0) = ((b &&& m) != 0#u8) := by
  rw [← u8_ofNat_and, u8_ne_zero]

theorem copy_loop_spec (bs : Slice U8) (off : Usize) (buf : Std.Array U8 48#usize) (i : Usize)
    (hi : i.val ≤ 48) (hb : off.val + 48 ≤ bs.length)
    (hbuf : ∀ j < i.val, buf.val[j]! = bs.val[off.val + j]!) :
    g1.coord_masked_loop bs off buf i ⦃ r => r.val = (bs.val.drop off.val).take 48 ⦄ := by
  unfold g1.coord_masked_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨b, hb'⟩
    step as ⟨o, ho⟩
    step as ⟨i3, hi3⟩
    apply copy_loop_spec bs off o i3 (by scalar_tac) hb
    intro j hj
    rw [ho, Std.Array.set_val_eq]
    by_cases hji : j = i.val
    · subst hji
      have : i.val < 48 := by scalar_tac
      have h2 : off.val + i.val < bs.val.length := by simp at hb ⊢; omega
      simp [hb', hi1, this]
      rw [List.getElem?_eq_getElem h2]; rfl
    · have := hbuf j (by scalar_tac)
      simpa [List.getElem?_set, Ne.symm hji] using this
  · simp only [WP.spec_ok]
    apply List.ext_getElem (by simp at hb ⊢; omega)
    intro j h1 h2
    have := hbuf j (by simp at h1; scalar_tac)
    rw [getElem!_pos buf.val j h1, getElem!_pos bs.val _ (by simp at h2 ⊢; omega)] at this
    rw [this, List.getElem_take, List.getElem_drop]
termination_by 48 - i.val
decreasing_by scalar_decr_tac

/-- `coord_masked`: the 48 octets at `off`, first octet masked to its low five bits. -/
@[step] theorem coord_masked_spec (bs : Slice U8) (off : Usize) (hb : off.val + 48 ≤ bs.length) :
    g1.coord_masked bs off ⦃ r =>
      limbsVal r.val = beU8 ((bs.val[off.val]! &&& 31#u8) :: (bs.val.drop (off.val + 1)).take 47) ⦄ := by
  unfold g1.coord_masked
  step with copy_loop_spec bs off (Std.Array.repeat 48#usize 0#u8) 0#usize (by simp) hb (by simp) as ⟨buf, hbuf⟩
  step as ⟨b, hb0⟩
  step as ⟨b1, hb1⟩
  step as ⟨buf2, hbuf2⟩
  step as ⟨s, hs⟩
  step with limbs_from_be_spec 6#usize s 0#usize (by simp [hs]) as ⟨r, hr⟩
  have hb1' : b1 = b &&& 31#u8 := UScalar.eq_of_val_eq hb1
  have hb0' : b = buf.val[0]! := by rw [hb0, getElem!_pos]
  rw [hr, hs, Array.val_to_slice, hbuf2, Std.Array.set_val_eq, hb1', hb0', hbuf, take48 bs off.val hb]
  simp [List.take_take]


/-! ## Decoders -/

/-- A Rust optional G1 point and a jam-lean one agree: both `none`, or both `some` of
    represented points. -/
def OptAff (o : Option g1.Aff) (v : Option JamCrypto.G1.Aff) : Prop :=
  match o, v with
  | none, none => True
  | some A, some a => AffRepr A a
  | _, _ => False

/-- **Uncompressed G1 decoding** equals jam-lean's `G1.decodeUncompressed`, at every offset. -/
@[step] theorem decode_uncompressed_spec (bs : Slice U8) (off : Usize) :
    g1.decode_uncompressed bs off ⦃ o => OptAff o (JamCrypto.G1.decodeUncompressed (byteArr bs.val) off.val) ⦄ := by
  unfold g1.decode_uncompressed
  rw [G1.decodeUncompressed_eq, byteArr_size]
  have hlen : bs.val.length = bs.length := rfl
  by_cases h1 : bs.length < 96
  · have : (Slice.len bs < 96#usize) = True := by simp [h1]
    simp only [this, ↓reduceIte, WP.spec_ok, show off.val + 96 > bs.val.length by omega, OptAff]
  · have : ¬ (Slice.len bs < 96#usize) := by simp; omega
    simp only [this, ↓reduceIte]
    step as ⟨i2, hi2⟩
    by_cases h2 : off.val > bs.length - 96
    · have : off > i2 := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok, show off.val + 96 > bs.val.length by omega, OptAff]
    · have : ¬ off > i2 := by scalar_tac
      have hb : off.val + 96 ≤ bs.length := by omega
      simp only [this, ↓reduceIte, show ¬ off.val + 96 > bs.val.length by omega]
      step as ⟨b0, hb0⟩
      have hg : (byteArr bs.val).get! off.val = UInt8.ofNat b0.val := by
        rw [byteArr_get _ _ (by omega), hb0]
      have hg48 : (byteArr bs.val).get! (off.val + 48) = UInt8.ofNat bs.val[off.val + 48]!.val := by
        rw [byteArr_get _ _ (by omega), getElem!_pos]
      rw [hg, hg48]
      have hb0' : bs.val[off.val]! = b0 := by rw [hb0, getElem!_pos]
      step as ⟨i3, hi3⟩
      have hi3' : i3 = b0 &&& 128#u8 := UScalar.eq_of_val_eq hi3
      rw [show (0x80 : UInt8) = UInt8.ofNat (128#u8).val from rfl, flag_eq, ← hi3']
      by_cases hc : (i3 != 0#u8) = true
      · simp only [hc, ↓reduceIte, WP.spec_ok, OptAff]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        step with coord_masked_spec bs off (by omega) as ⟨x, hx⟩
        step as ⟨i4, hi4⟩
        step with limbs_from_be_spec 6#usize bs i4 (by simp; omega) as ⟨y, hy⟩
        have hX : be48 (byteArr bs.val) off.val (UInt8.ofNat b0.val &&& 0x1f) = limbsVal x.val := by
          rw [show (0x1f : UInt8) = UInt8.ofNat (31#u8).val from rfl, ← u8_ofNat_and,
            be48_byteArr bs _ _ (by omega), hx, hb0']
        have hY : be48 (byteArr bs.val) (off.val + 48) (UInt8.ofNat bs.val[off.val + 48]!.val) = limbsVal y.val := by
          rw [be48_byteArr bs _ _ (by omega), hy, hi4, take48 bs _ (by omega)]
        rw [hX, hY]
        step as ⟨i5, hi5⟩
        have hi5' : i5 = b0 &&& 64#u8 := UScalar.eq_of_val_eq hi5
        rw [show (0x40 : UInt8) = UInt8.ofNat (64#u8).val from rfl, flag_eq, ← hi5']
        by_cases hc5 : (i5 != 0#u8) = true
        · simp only [hc5, ↓reduceIte]
          step as ⟨zb, hzb⟩
          by_cases hx0 : limbsVal x.val = 0
          · simp only [hzb, hx0, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
            step as ⟨zb1, hzb1⟩
            by_cases hy0 : limbsVal y.val = 0
            · simp only [hzb1, hy0, decide_true, ↓reduceIte, beq_self_eq_true]
              step with aff_inf_spec as ⟨A, hA⟩
              exact hA
            · simp [hzb1, hy0, OptAff]
          · simp [hzb, hx0, OptAff]
        · simp only [hc5, Bool.false_eq_true, ↓reduceIte]
          step as ⟨cb, hcb⟩
          by_cases hxc : limbsVal x.val < JamCrypto.Fq.P
          · simp only [hcb, hxc, decide_true, ↓reduceIte]
            step as ⟨cb1, hcb1⟩
            by_cases hyc : limbsVal y.val < JamCrypto.Fq.P
            · simp only [hcb1, hyc, decide_true, ↓reduceIte, not_le.mpr hxc, not_le.mpr hyc,
                decide_false, Bool.or_false, Bool.false_eq_true]
              step with fq_from_int_spec x hxc as ⟨f, hf⟩
              step with fq_from_int_spec y hyc as ⟨f1, hf1⟩
              step with on_curve_spec (A := ⟨f, f1, false⟩) (a := ⟨limbsVal x.val, limbsVal y.val, false⟩)
                ⟨hf, hf1, rfl⟩ as ⟨oc, hoc⟩
              rw [← hoc]
              split
              · simp only [WP.spec_ok, OptAff]; exact ⟨hf, hf1, rfl⟩
              · simp only [WP.spec_ok, OptAff]
            · simp [hcb1, hyc, OptAff, show JamCrypto.Fq.P ≤ limbsVal y.val by omega]
          · simp [hcb, hxc, OptAff, show JamCrypto.Fq.P ≤ limbsVal x.val by omega]

theorem flag_beq (b m : U8) : (UInt8.ofNat b.val &&& UInt8.ofNat m.val == 0) = decide ((b &&& m) = 0#u8) := by
  have := flag_eq b m
  by_cases h : (b &&& m) = 0#u8
  · simp only [h, bne_self_eq_false, decide_true] at this ⊢
    simpa using this
  · simp only [h, decide_false]
    have h' : ((b &&& m) != 0#u8) = true := by simpa using h
    rw [h'] at this
    simpa using this

/-- **Compressed G1 decoding** (with the subgroup check) equals jam-lean's `G1.decompress`. -/
@[step] theorem decompress_spec (bs : Slice U8) :
    g1.decompress bs ⦃ o => OptAff o (JamCrypto.G1.decompress (sbytes bs)) ⦄ := by
  unfold g1.decompress
  rw [G1.decompress_eq]
  have hlen : (sbytes bs).length = bs.length := by simp [Slice.length]
  by_cases h1 : bs.length = 48
  · have : ¬ (Slice.len bs != 48#usize) = true := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ↓reduceIte, hlen, h1, bne_self_eq_false]
    step as ⟨b0, hb0⟩
    have hhd : (sbytes bs).head! = UInt8.ofNat b0.val := by
      obtain ⟨c, rest, hcr⟩ : ∃ c rest, bs.val = c :: rest := by
        cases h' : bs.val with
        | nil => simp [Slice.length, h'] at h1
        | cons c r => exact ⟨c, r, rfl⟩
      simp [sbytes, hcr, hb0]
    have htl : (sbytes bs).tail = ((bs.val.drop 1).take 47).map fun b => UInt8.ofNat b.val := by
      have hv : bs.val.length = 48 := h1
      rw [List.take_of_length_le (by simp [hv])]
      simp [sbytes, List.drop_one, List.map_tail]
    rw [hhd, htl]
    have hb0' : bs.val[0]! = b0 := by rw [hb0, getElem!_pos]
    step as ⟨i1, hi1⟩
    have hi1' : i1 = b0 &&& 128#u8 := UScalar.eq_of_val_eq hi1
    rw [show (0x80 : UInt8) = UInt8.ofNat (128#u8).val from rfl, flag_beq, ← hi1']
    by_cases hc : i1 = 0#u8
    · simp only [hc, ↓reduceIte, decide_true, WP.spec_ok, OptAff]
    · simp only [hc, ↓reduceIte, decide_false, Bool.false_eq_true]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hi2' : i2 = b0 &&& 64#u8 := UScalar.eq_of_val_eq hi2
      have hi3' : i3 = b0 &&& 32#u8 := UScalar.eq_of_val_eq hi3
      step with coord_masked_spec bs 0#usize (by simp; scalar_tac) as ⟨x, hx⟩
      have hX : JamCrypto.Field.ofBE ((UInt8.ofNat b0.val &&& 0x1f) ::
          ((bs.val.drop 1).take 47).map fun b => UInt8.ofNat b.val) = limbsVal x.val := by
        rw [show (0x1f : UInt8) = UInt8.ofNat (31#u8).val from rfl, ← u8_ofNat_and]
        have := ofBE_map ((b0 &&& 31#u8) :: (bs.val.drop 1).take 47)
        simp only [List.map_cons] at this
        rw [this, hx, hb0']
      rw [hX, show (0x40 : UInt8) = UInt8.ofNat (64#u8).val from rfl, flag_eq, ← hi2',
        show (0x20 : UInt8) = UInt8.ofNat (32#u8).val from rfl, flag_eq, ← hi3']
      by_cases hc2 : (i2 != 0#u8) = true
      · simp only [hc2, ↓reduceIte]
        by_cases hc3 : (i3 != 0#u8) = true
        · simp only [hc3, ↓reduceIte, Bool.true_or, WP.spec_ok, OptAff]
        · simp only [hc3, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          step as ⟨zb, hzb⟩
          by_cases hx0 : limbsVal x.val = 0
          · simp only [hzb, hx0, decide_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
            step with aff_inf_spec as ⟨A, hA⟩
            exact hA
          · simp [hzb, hx0, OptAff]
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        step as ⟨cb, hcb⟩
        by_cases hxc : limbsVal x.val < JamCrypto.Fq.P
        · simp only [hcb, hxc, decide_true, ↓reduceIte, not_le.mpr hxc]
          step with fq_from_int_spec x hxc as ⟨xe, hxe⟩
          step as ⟨f, hf⟩
          step as ⟨f1, hf1⟩
          step as ⟨f2, hf2⟩
          step as ⟨y2, hy2⟩
          step as ⟨y0, hy0⟩
          step as ⟨f3, hf3⟩
          step as ⟨b1, hb1⟩
          by_cases heq : JamCrypto.Fq.sq ((JamCrypto.Fq.add (JamCrypto.Fq.mul (JamCrypto.Fq.sq (limbsVal x.val)) (limbsVal x.val)) 4) ^ ((JamCrypto.Fq.P + 1) / 4) % JamCrypto.Fq.P) =
              JamCrypto.Fq.add (JamCrypto.Fq.mul (JamCrypto.Fq.sq (limbsVal x.val)) (limbsVal x.val)) 4
          · simp only [hb1, heq, decide_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
            step as ⟨b2, hb2⟩
            generalize (JamCrypto.Fq.add (JamCrypto.Fq.mul (JamCrypto.Fq.sq (limbsVal x.val)) (limbsVal x.val)) 4) ^
              ((JamCrypto.Fq.P + 1) / 4) % JamCrypto.Fq.P = ys at hy0 hb2 ⊢
            have hsel : (if b2 = (i3 != 0#u8) then ok y0 else fq.neg y0) ⦃ y =>
                FqRepr y (if (decide (ys > (JamCrypto.Fq.P - 1) / 2) == (i3 != 0#u8)) = true then ys
                  else JamCrypto.Fq.neg ys) ⦄ := by
              rw [← hb2]
              by_cases hs : b2 = (i3 != 0#u8)
              · simp only [hs, ↓reduceIte, beq_self_eq_true, WP.spec_ok]
                exact hy0
              · have : (b2 == (i3 != 0#u8)) = false := by simpa using hs
                simp only [hs, ↓reduceIte, this, Bool.false_eq_true]
                exact fq_neg_spec hy0
            step with hsel as ⟨y, hy⟩
            generalize (if (decide (ys > (JamCrypto.Fq.P - 1) / 2) == (i3 != 0#u8)) = true then ys
                  else JamCrypto.Fq.neg ys) = Y at hy ⊢
            step with in_subgroup_spec (A := ⟨xe, y, false⟩) (a := ⟨limbsVal x.val, Y, false⟩)
              ⟨hxe, hy, rfl⟩ as ⟨sg, hsg⟩
            rw [← hsg]
            split
            · simp only [WP.spec_ok, OptAff]; exact ⟨hxe, hy, rfl⟩
            · simp only [WP.spec_ok, OptAff]
          · simp [hb1, heq, OptAff]
        · simp [hcb, hxc, OptAff, show JamCrypto.Fq.P ≤ limbsVal x.val by omega]
  · have : (Slice.len bs != 48#usize) = true := by simp; scalar_tac
    have h2 : ((sbytes bs).length != 48) = true := by rw [hlen]; simp [h1]
    simp only [this, ↓reduceIte, h2, WP.spec_ok, OptAff]

/-! ## G2 decoding -/

theorem num_loop_spec (bs : Slice U8) (off : Usize) (buf : Std.Array U8 48#usize) (i : Usize)
    (hi : i.val ≤ 48) (hb : off.val + 48 ≤ bs.length)
    (hbuf : ∀ j < i.val, buf.val[j]! = bs.val[off.val + j]!) :
    pairing.num_loop bs off buf i ⦃ r => r.val = (bs.val.drop off.val).take 48 ⦄ := by
  unfold pairing.num_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨b, hb'⟩
    step as ⟨o, ho⟩
    step as ⟨i3, hi3⟩
    apply num_loop_spec bs off o i3 (by scalar_tac) hb
    intro j hj
    rw [ho, Std.Array.set_val_eq]
    by_cases hji : j = i.val
    · subst hji
      have : i.val < 48 := by scalar_tac
      have h2 : off.val + i.val < bs.val.length := by simp at hb ⊢; omega
      simp [hb', hi1, this]
      rw [List.getElem?_eq_getElem h2]; rfl
    · have := hbuf j (by scalar_tac)
      simpa [List.getElem?_set, Ne.symm hji] using this
  · simp only [WP.spec_ok]
    apply List.ext_getElem (by simp at hb ⊢; omega)
    intro j h1 h2
    have := hbuf j (by simp at h1; scalar_tac)
    rw [getElem!_pos buf.val j h1, getElem!_pos bs.val _ (by simp at h2 ⊢; omega)] at this
    rw [this, List.getElem_take, List.getElem_drop]
termination_by 48 - i.val
decreasing_by scalar_decr_tac

/-- `num`: the 48 octets at `off` as a number, the first masked to five bits if `mask`. -/
@[step] theorem num_spec (bs : Slice U8) (off : Usize) (mask : Bool) (hb : off.val + 48 ≤ bs.length) :
    pairing.num bs off mask ⦃ r =>
      limbsVal r.val = beU8 ((if mask then bs.val[off.val]! &&& 31#u8 else bs.val[off.val]!) ::
        (bs.val.drop (off.val + 1)).take 47) ⦄ := by
  unfold pairing.num
  step with num_loop_spec bs off (Std.Array.repeat 48#usize 0#u8) 0#usize (by simp) hb (by simp) as ⟨buf, hbuf⟩
  cases mask
  · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    step as ⟨s, hs⟩
    step with limbs_from_be_spec 6#usize s 0#usize (by simp [hs]) as ⟨r, hr⟩
    rw [hr, hs, Array.val_to_slice, hbuf, take48 bs off.val hb]
    simp [List.take_take]
  · simp only [↓reduceIte]
    step as ⟨b, hb0⟩
    step as ⟨b1, hb1⟩
    step as ⟨buf2, hbuf2⟩
    step as ⟨s, hs⟩
    step with limbs_from_be_spec 6#usize s 0#usize (by simp [hs]) as ⟨r, hr⟩
    have hb1' : b1 = b &&& 31#u8 := UScalar.eq_of_val_eq hb1
    have hb0' : b = buf.val[0]! := by rw [hb0, getElem!_pos]
    rw [hr, hs, Array.val_to_slice, hbuf2, Std.Array.set_val_eq, hb1', hb0', hbuf, take48 bs off.val hb]
    simp [List.take_take]

/-- A Rust optional G2 point and a jam-lean one agree. -/
def OptG2 (o : Option pairing.G2) (v : Option JamCrypto.Pairing.G2) : Prop :=
  match o, v with
  | none, none => True
  | some A, some a => G2Repr A a
  | _, _ => False

/-- **G2 decoding** (uncompressed, on the twist) equals jam-lean's `Pairing.G2.decode`. -/
@[step] theorem g2_decode_spec (bs : Slice U8) :
    pairing.g2_decode bs ⦃ o => OptG2 o (JamCrypto.Pairing.G2.decode (byteArr bs.val)) ⦄ := by
  unfold pairing.g2_decode
  rw [G2.g2_decode_eq, byteArr_size]
  have hlen : bs.val.length = bs.length := rfl
  by_cases h1 : bs.length = 192
  · have : ¬ (Slice.len bs != 192#usize) = true := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ↓reduceIte, hlen, h1, bne_self_eq_false]
    step as ⟨b0, hb0⟩
    have hg : ∀ k, k + 48 ≤ 192 → (byteArr bs.val).get! k = UInt8.ofNat bs.val[k]!.val := by
      intro k hk; rw [byteArr_get _ _ (by omega), getElem!_pos]
    have hb0' : bs.val[0]! = b0 := by rw [hb0, getElem!_pos]
    rw [hg 0 (by omega), hg 48 (by omega), hg 96 (by omega), hg 144 (by omega), hb0']
    step as ⟨i1, hi1⟩
    have hi1' : i1 = b0 &&& 128#u8 := UScalar.eq_of_val_eq hi1
    rw [show (0x80 : UInt8) = UInt8.ofNat (128#u8).val from rfl, flag_eq, ← hi1']
    by_cases hc : (i1 != 0#u8) = true
    · simp only [hc, ↓reduceIte, WP.spec_ok, OptG2]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      step with num_spec bs 0#usize true (by simp; omega) as ⟨x1, hx1⟩
      step with num_spec bs 48#usize false (by simp; omega) as ⟨x0, hx0⟩
      step with num_spec bs 96#usize false (by simp; omega) as ⟨y1, hy1⟩
      step with num_spec bs 144#usize false (by simp; omega) as ⟨y0, hy0⟩
      have e1 : be48 (byteArr bs.val) 0 (UInt8.ofNat b0.val &&& 0x1f) = limbsVal x1.val := by
        rw [show (0x1f : UInt8) = UInt8.ofNat (31#u8).val from rfl, ← u8_ofNat_and,
          be48_byteArr bs _ _ (by omega), hx1, hb0']; rfl
      have e2 : ∀ (k : Nat) (r : Std.Array U64 6#usize), k + 48 ≤ 192 →
          limbsVal r.val = beU8 ((if false = true then bs.val[k]! &&& 31#u8 else bs.val[k]!) ::
            (bs.val.drop (k + 1)).take 47) →
          be48 (byteArr bs.val) k (UInt8.ofNat bs.val[k]!.val) = limbsVal r.val := by
        intro k r hk hr
        rw [be48_byteArr bs _ _ (by omega), hr]; rfl
      rw [e1, e2 48 x0 (by norm_num) hx0, e2 96 y1 (by norm_num) hy1, e2 144 y0 (by norm_num) hy0]
      step as ⟨i2, hi2⟩
      have hi2' : i2 = b0 &&& 64#u8 := UScalar.eq_of_val_eq hi2
      rw [show (0x40 : UInt8) = UInt8.ofNat (64#u8).val from rfl, flag_eq, ← hi2']
      by_cases hc2 : (i2 != 0#u8) = true
      · simp only [hc2, ↓reduceIte]
        step as ⟨z0, hz0⟩
        by_cases h0 : limbsVal x0.val = 0
        · simp only [hz0, h0, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
          step as ⟨z1, hz1⟩
          by_cases h1' : limbsVal x1.val = 0
          · simp only [hz1, h1', decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
            step as ⟨z2, hz2⟩
            by_cases h2' : limbsVal y0.val = 0
            · simp only [hz2, h2', decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
              step as ⟨z3, hz3⟩
              by_cases h3' : limbsVal y1.val = 0
              · simp only [hz3, h3', decide_true, ↓reduceIte, beq_self_eq_true]
                step with fq2_zero_spec as ⟨f, hf⟩
                exact ⟨hf, hf, rfl⟩
              · simp [hz3, h3', OptG2]
            · simp [hz2, h2', OptG2]
          · simp [hz1, h1', OptG2]
        · simp [hz0, h0, OptG2]
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        step as ⟨c0, hc0⟩
        by_cases k0 : limbsVal x0.val < JamCrypto.Fq.P
        · simp only [hc0, k0, decide_true, ↓reduceIte]
          step as ⟨c1, hc1⟩
          by_cases k1 : limbsVal x1.val < JamCrypto.Fq.P
          · simp only [hc1, k1, decide_true, ↓reduceIte]
            step as ⟨c2, hc2'⟩
            by_cases k2 : limbsVal y0.val < JamCrypto.Fq.P
            · simp only [hc2', k2, decide_true, ↓reduceIte]
              step as ⟨c3, hc3⟩
              by_cases k3 : limbsVal y1.val < JamCrypto.Fq.P
              · simp only [hc3, k3, decide_true, ↓reduceIte, not_le.mpr k0, not_le.mpr k1,
                  not_le.mpr k2, not_le.mpr k3, decide_false, Bool.or_false, Bool.false_eq_true]
                step with fq_from_int_spec x0 k0 as ⟨f, hf⟩
                step with fq_from_int_spec x1 k1 as ⟨f1, hf1⟩
                step with fq_from_int_spec y0 k2 as ⟨f2, hf2⟩
                step with fq_from_int_spec y1 k3 as ⟨f3, hf3⟩
                step with fq_from_u64_spec 4#u64 as ⟨f4, hf4⟩
                step with fq_zero_spec as ⟨f5, hf5⟩
                step with fq2_mul_xi_spec (X := ⟨f4, f5⟩) (x := ⟨4, 0⟩) ⟨hf4, hf5⟩ as ⟨b21, hb21⟩
                step with fq2_sq_spec (X := ⟨f2, f3⟩) (x := ⟨limbsVal y0.val, limbsVal y1.val⟩) ⟨hf2, hf3⟩ as ⟨f6, hf6⟩
                step with fq2_sq_spec (X := ⟨f, f1⟩) (x := ⟨limbsVal x0.val, limbsVal x1.val⟩) ⟨hf, hf1⟩ as ⟨f7, hf7⟩
                step with fq2_mul_spec hf7 (Y := ⟨f, f1⟩) (y := ⟨limbsVal x0.val, limbsVal x1.val⟩) ⟨hf, hf1⟩ as ⟨f8, hf8⟩
                step with fq2_add_spec hf8 hb21 as ⟨f9, hf9⟩
                step with fq2_eq_spec hf6 hf9 as ⟨b4, hb4⟩
                rw [← hb4]
                split
                · simp only [WP.spec_ok, OptG2]; exact ⟨⟨hf, hf1⟩, ⟨hf2, hf3⟩, rfl⟩
                · simp only [WP.spec_ok, OptG2]
              · simp [hc3, k3, OptG2, show JamCrypto.Fq.P ≤ limbsVal y1.val by omega]
            · simp [hc2', k2, OptG2, show JamCrypto.Fq.P ≤ limbsVal y0.val by omega]
          · simp [hc1, k1, OptG2, show JamCrypto.Fq.P ≤ limbsVal x1.val by omega]
        · simp [hc0, k0, OptG2, show JamCrypto.Fq.P ≤ limbsVal x0.val by omega]
  · have : (Slice.len bs != 192#usize) = true := by simp; scalar_tac
    have h2 : (bs.val.length != 192) = true := by rw [hlen]; simpa using h1
    simp only [this, ↓reduceIte, h2, WP.spec_ok, OptG2]

end Refines.JamBls12381
