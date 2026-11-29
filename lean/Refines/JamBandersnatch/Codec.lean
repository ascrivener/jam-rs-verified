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

end Refines.JamBandersnatch
