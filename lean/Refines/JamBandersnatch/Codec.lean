import Refines.JamBandersnatch.Edwards
import Bridge.Bandersnatch
import Mathlib.Tactic.IntervalCases

/-! # Point and scalar encodings (`crates/jam-bandersnatch/src/codec.rs`) -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_bandersnatch Refines.JamCryptoField Bridge
open JamCrypto (Point)
open JamCrypto.Bandersnatch (q r curve)

/-! ## Octets -/

theorem leToNat_map (l : List U8) : JamCrypto.Modular.leToNat (l.map fun b => UInt8.ofNat b.val) = leU8 l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, Spec.Bandersnatch.leToNat_cons, ih, leU8]
    congr 1; simp

theorem leU8_lt (l : List U8) : leU8 l < 256 ^ l.length := by
  induction l with
  | nil => simp [leU8]
  | cons b l ih =>
    simp only [leU8, List.length_cons, pow_succ]
    have : b.val < 256 := by scalar_tac
    nlinarith

theorem natToLE_leU8 (l : List U8) : JamCrypto.Modular.natToLE l.length (leU8 l) =
    l.map fun b => UInt8.ofNat b.val := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, Spec.Bandersnatch.natToLE_succ, List.map_cons, leU8]
    have hb : b.val < 256 := by scalar_tac
    congr 1
    · congr 1; omega
    · rw [show (b.val + 256 * leU8 l) / 256 = leU8 l by omega, ih]

theorem last32_split (l : List U8) (hl : l.length = 32) :
    l = l.take 31 ++ [l[31]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop 31 l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega)]
  simp [List.drop_eq_nil_of_le (show l.length ≤ 32 by omega)]

theorem set31_eq (l : List U8) (hl : l.length = 32) (x : U8) :
    l.set 31 x = l.take 31 ++ [x] := by
  rw [List.set_eq_take_append_cons_drop]
  simp [hl]

/-- The top octet of a 32-octet string whose value is below $2^{255}$ is below 128. -/
theorem top_lt (l : List U8) (hl : l.length = 32) (hv : leU8 l < 2 ^ 255) : (l[31]'(by omega)).val < 128 := by
  have e := last32_split l hl
  have hlen : (l.take 31).length = 31 := by simp; omega
  rw [e, leU8_append, hlen] at hv
  simp only [leU8, Nat.mul_zero, Nat.add_zero] at hv
  omega

/-- Replacing the top octet $y$ of a 32-octet string by $y + 128$ adds $2^{255}$. -/
theorem leU8_set_top (l : List U8) (hl : l.length = 32) (x : U8)
    (hx : x.val = (l[31]'(by omega)).val + 128) : leU8 (l.set 31 x) = leU8 l + 2 ^ 255 := by
  have e := last32_split l hl
  have hlen : (l.take 31).length = 31 := by simp; omega
  rw [set31_eq l hl, leU8_append, hlen]
  conv_rhs => rw [e, leU8_append, hlen]
  simp only [leU8, Nat.mul_zero, Nat.add_zero, hx]
  omega

/-! ## Encoding -/

theorem or128 (n : Nat) (h : n < 128) : n ||| 128 = n + 128 := by
  interval_cases n <;> rfl

theorem q_lt_2_255 : q < 2 ^ 255 := by rw [Spec.Bandersnatch.q_eq]; norm_num

/-- **Point encoding**: jam-lean's `Bandersnatch.encode`. -/
@[step] theorem encode_spec {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    codec.encode P ⦃ out => abytes out = JamCrypto.Bandersnatch.encode p ⦄ := by
  unfold codec.encode
  step with to_affine_spec hP as ⟨x, y, hx, hy⟩
  step with fr_to_le_spec hy as ⟨out, hout⟩
  step with fr_gt_half_spec hx as ⟨b, hb⟩
  have hlen : out.val.length = 32 := by simp
  have hyq : (curve.toAffine p).2 < 2 ^ 255 := lt_trans hy.2 q_lt_2_255
  rw [Spec.Bandersnatch.encode_eq]
  by_cases hg : (curve.toAffine p).1 > (q - 1) / 2
  · simp only [hb, hg, decide_true, ↓reduceIte]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨out1, hout1⟩
    have htop := top_lt out.val hlen (by rw [hout]; exact hyq)
    have hi1v : i1.val = (out.val[31]'(by omega)).val + 128 := by
      rw [hi1, UScalar.val_or, hi]
      generalize hy : (out.val[31]'(by omega)) = y at htop ⊢
      have : (128#u8 : U8).val = 128 := rfl
      rw [this]
      exact or128 _ htop
    have hv : leU8 out1.val = (curve.toAffine p).2 + 2 ^ 255 := by
      rw [hout1, Std.Array.set_val_eq, show ((31#usize : Usize).val) = 31 from rfl,
        leU8_set_top _ hlen _ (by simpa using hi1v), hout]
    have hlen1 : out1.val.length = 32 := by simp
    have key := natToLE_leU8 out1.val
    rw [hlen1, hv] at key
    exact key.symm
  · simp only [hb, hg, decide_false, ↓reduceIte, Bool.false_eq_true, WP.spec_ok, Nat.add_zero]
    have key := natToLE_leU8 out.val
    rw [hlen, hout] at key
    exact key.symm

/-! ## Decoding -/

/-- A Rust optional point and a jam-lean optional point agree. -/
def OptPt (o : Option edwards.Point) (v : Option Point) : Prop :=
  match o, v with
  | none, none => True
  | some P, some p => PtRepr P p
  | _, _ => False

theorem copy_loop_spec (bs : Slice U8) (off : Usize) (yb : Std.Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 32) (hb : off.val + 32 ≤ bs.length) :
    codec.decode_on_curve_at_loop bs off yb i ⦃ r =>
      r.val = yb.val.take i.val ++ (bs.val.drop (off.val + i.val)).take (32 - i.val) ⦄ := by
  unfold codec.decode_on_curve_at_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨b, hb'⟩
    step as ⟨a, ha⟩
    step as ⟨i3, hi3⟩
    step with copy_loop_spec bs off a i3 (by scalar_tac) hb as ⟨r, hr⟩
    have hi32 : i.val < 32 := by scalar_tac
    have hlen : yb.val.length = 32 := by simp
    rw [hr, ha, Std.Array.set_val_eq, hi3, List.take_add_one, List.getElem?_set_self (by omega),
      List.take_set_of_le (by omega)]
    have hidx : off.val + i.val < bs.val.length := by scalar_tac
    rw [show 32 - i.val = (32 - (i.val + 1)) + 1 by omega, List.drop_eq_getElem_cons hidx,
      List.take_succ_cons, show off.val + i.val + 1 = off.val + (i.val + 1) by omega]
    simp [hb', hi1]
  · have : i.val = 32 := by scalar_tac
    simp [this, List.take_of_length_le]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

theorem leU8_singleton (x : U8) : leU8 [x] = x.val := by simp [leU8]

theorem leU8_last32 (l : List U8) (hl : l.length = 32) :
    leU8 l = leU8 (l.take 31) + 2 ^ 248 * (l[31]'(by omega)).val := by
  have e := congrArg leU8 (last32_split l hl)
  have hlen : (l.take 31).length = 31 := by simp; omega
  rw [leU8_append, hlen, leU8_singleton] at e
  rw [e]; norm_num

theorem leU8_clear_top (l : List U8) (hl : l.length = 32) (x : U8)
    (hx : x.val = (l[31]'(by omega)).val % 128) : leU8 (l.set 31 x) = leU8 l % 2 ^ 255 := by
  have hlen : (l.take 31).length = 31 := by simp; omega
  have hA := leU8_lt (l.take 31)
  rw [hlen] at hA
  rw [set31_eq l hl, leU8_append, hlen, leU8_singleton, leU8_last32 l hl, hx]
  have : (l[31]'(by omega)).val < 256 := by scalar_tac
  generalize (l[31]'(by omega)).val = y at *
  generalize leU8 (l.take 31) = A at *
  omega

theorem leU8_top (l : List U8) (hl : l.length = 32) :
    (leU8 l / 2 ^ 255 = 1) ↔ (l[31]'(by omega)).val ≥ 128 := by
  have hlen : (l.take 31).length = 31 := by simp; omega
  have hA := leU8_lt (l.take 31)
  rw [hlen] at hA
  rw [leU8_last32 l hl]
  have : (l[31]'(by omega)).val < 256 := by scalar_tac
  generalize (l[31]'(by omega)).val = y at *
  generalize leU8 (l.take 31) = A at *
  omega

theorem sbytes_window (bs : Slice U8) (off : Nat) :
    ((sbytes bs).drop off).take 32 = ((bs.val.drop off).take 32).map fun b => UInt8.ofNat b.val := by
  simp [sbytes, List.map_drop, List.map_take]

set_option maxHeartbeats 1000000 in
/-- **Decoding on the curve**: the 32 octets at `off` decode as jam-lean's `decodeOnCurve`. -/
@[step] theorem decode_on_curve_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    codec.decode_on_curve_at bs off ⦃ o =>
      OptPt o (JamCrypto.Bandersnatch.decodeOnCurve (((sbytes bs).drop off.val).take 32)) ⦄ := by
  unfold codec.decode_on_curve_at
  step with copy_loop_spec bs off (Std.Array.repeat 32#usize 0#u8) 0#usize (by simp) hb as ⟨yb1, hyb1⟩
  simp only [List.take_zero, List.nil_append, Nat.add_zero, Nat.sub_zero] at hyb1
  generalize hL : (bs.val.drop off.val).take 32 = L at hyb1
  have hLlen : L.length = 32 := by rw [← hL]; simp; scalar_tac
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨yb2, hyb2⟩
  step as ⟨s, hs⟩
  have hyb2v : leU8 yb2.val = leU8 L % 2 ^ 255 := by
    rw [hyb2, Std.Array.set_val_eq, show ((31#usize : Usize).val) = 31 from rfl, hyb1]
    apply leU8_clear_top _ hLlen
    rw [hi1, hi]; simp [hyb1]
  have hneg : (i ≥ 128#u8) ↔ (leU8 L / 2 ^ 255 = 1) := by
    rw [leU8_top L hLlen, hi]; simp [hyb1]
  step with fr_from_le_checked_spec s 0#usize (by simp [hs]) as ⟨o, ho⟩
  have hsv : leU8 ((s.val.drop 0).take 32) = leU8 L % 2 ^ 255 := by
    simp [hs, List.take_of_length_le, hyb2v]
  rw [hsv] at ho
  rw [sbytes_window, hL, Spec.Bandersnatch.decodeOnCurve_eq, leToNat_map]
  have hlen32 : ((L.map fun b => UInt8.ofNat b.val).length == 32) = true := by simp [hLlen]
  simp only [hlen32, ↓reduceIte, Option.bind_some]
  generalize hn : leU8 L = n at *
  by_cases hy : n % 2 ^ 255 < q
  · simp only [hy, ↓reduceIte] at ho ⊢
    obtain ⟨y, rfl, hyr⟩ := ho
    simp only [Option.bind_some]
    step with fr_sq_spec hyr as ⟨y2, hy2⟩
    step with fr_mul_spec D_repr hy2 as ⟨f, hf⟩
    step with fr_sub_spec A_repr hf as ⟨den, hden⟩
    step with fr_is_zero_spec hden as ⟨b, hb'⟩
    generalize hD : JamCrypto.Modular.subMod curve.a (curve.d * (n % 2 ^ 255 * (n % 2 ^ 255) % q) % q) q = D
      at hden hb' ⊢
    by_cases hD0 : D = 0
    · simp [hb', hD0, OptPt]
    · have hD0' : (D != 0) = true := by simpa using hD0
      simp only [hb', hD0, decide_false, ↓reduceIte, Bool.false_eq_true, hD0', Option.bind_some]
      step with fr_one_spec as ⟨f1, hf1⟩
      step with fr_sub_spec hf1 hy2 as ⟨f2, hf2⟩
      step with fr_inv_spec hden as ⟨f3, hf3⟩
      step with fr_mul_spec hf2 hf3 as ⟨f4, hf4⟩
      step with fr_sqrt_spec hf4 as ⟨o1, ho1⟩
      generalize JamCrypto.Bandersnatch.sqrt _ = sv at ho1 ⊢
      cases o1 with
      | none =>
        cases sv with
        | none => simp [OptPt]
        | some _ => simp [OptFr] at ho1
      | some x =>
        cases sv with
        | none => simp [OptFr] at ho1
        | some xv =>
          simp only [OptFr] at ho1
          simp only [Option.bind_some]
          step with fr_neg_spec ho1 as ⟨nx, hnx⟩
          step with fr_to_int_spec hnx as ⟨a, ha⟩
          step with fr_to_int_spec ho1 as ⟨a1, ha1⟩
          step as ⟨b1, hb1⟩
          rw [ha, ha1] at hb1
          have hneg' : (n / 2 ^ 255 == 1) = true ↔ i ≥ 128#u8 := by rw [hneg]; simp
          by_cases hlt : JamCrypto.Modular.subMod 0 xv q < xv
          · have hb1' : b1 = true := by rw [hb1]; simpa using hlt
            have hmin : min xv (JamCrypto.Modular.subMod 0 xv q) = JamCrypto.Modular.subMod 0 xv q :=
              min_eq_right (le_of_lt hlt)
            have hmax : max xv (JamCrypto.Modular.subMod 0 xv q) = xv := max_eq_left (le_of_lt hlt)
            simp only [hb1', not_true_eq_false, ↓reduceIte, hmin, hmax]
            by_cases hg : i ≥ 128#u8
            · simp only [hg, ↓reduceIte, hneg'.mpr hg]
              step with of_affine_spec ho1 hyr as ⟨p, hp⟩
              exact hp
            · have : (n / 2 ^ 255 == 1) = false := by
                cases h : (n / 2 ^ 255 == 1)
                · rfl
                · exact absurd (hneg'.mp h) hg
              simp only [hg, ↓reduceIte, this, Bool.false_eq_true]
              step with of_affine_spec hnx hyr as ⟨p, hp⟩
              exact hp
          · have hb1' : b1 = false := by rw [hb1]; simpa using hlt
            have hle : xv ≤ JamCrypto.Modular.subMod 0 xv q := by omega
            have hmin : min xv (JamCrypto.Modular.subMod 0 xv q) = xv := min_eq_left hle
            have hmax : max xv (JamCrypto.Modular.subMod 0 xv q) = JamCrypto.Modular.subMod 0 xv q :=
              max_eq_right hle
            simp only [hb1', Bool.false_eq_true, not_false_eq_true, ↓reduceIte, hmin, hmax]
            by_cases hg : i ≥ 128#u8
            · simp only [hg, ↓reduceIte, hneg'.mpr hg]
              step with of_affine_spec hnx hyr as ⟨p, hp⟩
              exact hp
            · have : (n / 2 ^ 255 == 1) = false := by
                cases h : (n / 2 ^ 255 == 1)
                · rfl
                · exact absurd (hneg'.mp h) hg
              simp only [hg, ↓reduceIte, this, Bool.false_eq_true]
              step with of_affine_spec ho1 hyr as ⟨p, hp⟩
              exact hp
  · simp only [hy, ↓reduceIte] at ho ⊢
    subst ho
    simp [OptPt]

@[step] theorem decode_on_curve_spec (bs : Slice U8) :
    codec.decode_on_curve bs ⦃ o => OptPt o (JamCrypto.Bandersnatch.decodeOnCurve (sbytes bs)) ⦄ := by
  unfold codec.decode_on_curve
  by_cases hl : bs.length = 32
  · have : ¬ (Slice.len bs != 32#usize) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte]
    step with decode_on_curve_at_spec bs 0#usize (by simp; omega) as ⟨o, ho⟩
    have : ((sbytes bs).drop (0#usize : Usize).val).take 32 = sbytes bs := by
      simp [List.take_of_length_le, hl]
    rw [this] at ho; exact ho
  · have : (Slice.len bs != 32#usize) = true := by
      simp; intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [Spec.Bandersnatch.decodeOnCurve_eq]
    have : ((sbytes bs).length == 32) = false := by simp [sbytes]; exact hl
    simp [this, OptPt]

theorem order_minus_1_val : limbsVal codec.ORDER_MINUS_1.val = r - 1 := by
  rw [Spec.Bandersnatch.r_eq]; unfold codec.ORDER_MINUS_1; simp [limbsVal, Std.Array.make]

theorem order_val : limbsVal codec.ORDER.val = r := by
  rw [Spec.Bandersnatch.r_eq]; unfold codec.ORDER; simp [limbsVal, Std.Array.make]

/-- The subgroup check: jam-lean's `inSubgroup` ($[r-1]P = -P$). -/
@[step] theorem in_subgroup_spec {P : edwards.Point} {p : Point} (hP : PtRepr P p) :
    codec.in_subgroup P ⦃ b => b = JamCrypto.Bandersnatch.inSubgroup p ⦄ := by
  unfold codec.in_subgroup
  step with smul_spec codec.ORDER_MINUS_1 hP as ⟨P1, hP1⟩
  step with neg_spec hP as ⟨P2, hP2⟩
  step with eq_spec hP1 hP2 as ⟨b, hb⟩
  rw [hb, Spec.Bandersnatch.inSubgroup_eq, order_minus_1_val]

/-- **Point decoding** (string_to_point): the 32 octets at `off` decode as jam-lean's `decode`. -/
@[step] theorem decode_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    codec.decode_at bs off ⦃ o =>
      OptPt o (JamCrypto.Bandersnatch.decode (((sbytes bs).drop off.val).take 32)) ⦄ := by
  unfold codec.decode_at
  step with decode_on_curve_at_spec bs off hb as ⟨o, ho⟩
  rw [Spec.Bandersnatch.decode_eq]
  generalize JamCrypto.Bandersnatch.decodeOnCurve _ = v at ho ⊢
  cases o with
  | none => cases v <;> simp_all [OptPt]
  | some P =>
    cases v with
    | none => simp [OptPt] at ho
    | some p =>
      simp only [OptPt] at ho
      simp only [Option.bind_some]
      step with in_subgroup_spec ho as ⟨b, hb'⟩
      by_cases hs : JamCrypto.Bandersnatch.inSubgroup p = true
      · simp [hb', hs, OptPt, ho]
      · have : JamCrypto.Bandersnatch.inSubgroup p = false := by simpa using hs
        simp [hb', this, OptPt]

/-- dec_scalar: the 32-octet little-endian integer at `off`, if it is below $r$. -/
@[step] theorem decode_scalar_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    codec.decode_scalar_at bs off ⦃ o =>
      let v := JamCrypto.Modular.leToNat (((sbytes bs).drop off.val).take 32)
      if v < r then ∃ s, o = some s ∧ limbsVal s.val = v else o = none ⦄ := by
  unfold codec.decode_scalar_at
  step with limbs_from_le_spec 4#usize bs off (by simpa using hb) as ⟨s, hs⟩
  step as ⟨b, hb'⟩
  rw [sbytes_window, leToNat_map]
  simp only at hs
  rw [hb', order_val, hs]
  by_cases hlt : leU8 ((bs.val.drop off.val).take 32) < r
  · simp [hlt, hs]
  · simp [hlt]

/-- The 16-octet little-endian integer at `off` (as limbs). -/
@[step] theorem decode_scalar16_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 16 ≤ bs.length) :
    codec.decode_scalar16_at bs off ⦃ s =>
      limbsVal s.val = JamCrypto.Modular.leToNat (((sbytes bs).drop off.val).take 16) ⦄ := by
  unfold codec.decode_scalar16_at
  step with limbs_from_le_spec 2#usize bs off (by simpa using hb) as ⟨lo, hlo⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e : ((bs.val.drop off.val).take 16).map (fun b => UInt8.ofNat b.val) =
      ((sbytes bs).drop off.val).take 16 := by simp [sbytes, List.map_drop, List.map_take]
  rw [← e, leToNat_map]
  simp only at hlo
  rw [← hlo]
  have h2 := limbsVal_drop lo.val 0 (by simp)
  have h3 := limbsVal_drop lo.val 1 (by simp)
  simp only [List.drop_zero, Nat.zero_add] at h2 h3
  have h4 : lo.val.drop 2 = [] := by simp
  simp only [h4, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at h3
  simp [Std.Array.make, limbsVal, h2, h3, hi, hi1]

end Refines.JamBandersnatch
