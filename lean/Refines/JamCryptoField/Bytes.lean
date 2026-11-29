import Refines.JamCryptoField.Limbs

/-! # Octet strings ↔ limbs (`mont.rs`: `limbs_from_le`, `limbs_from_be`, `limbs_to_le`)

`leU8 l` and `beU8 l` read Aeneas octets little-endian and big-endian; `Spec.CryptoField` relates them to
jam-lean's `leToNat` / `beToNat` through `Bridge.sbytes`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

/-- Little-endian value of Aeneas octets. -/
def leU8 : List U8 → Nat
  | [] => 0
  | b :: l => b.val + 256 * leU8 l

/-- Big-endian value of Aeneas octets. -/
def beU8 (l : List U8) : Nat := l.foldl (fun acc b => 256 * acc + b.val) 0

theorem leU8_append (l1 l2 : List U8) : leU8 (l1 ++ l2) = leU8 l1 + 256 ^ l1.length * leU8 l2 := by
  induction l1 with
  | nil => simp [leU8]
  | cons x l ih => simp only [List.cons_append, leU8, ih, List.length_cons, pow_succ]; ring

theorem take_succ_drop (l : List U8) (a n : Nat) (h : a + n < l.length) :
    (l.drop a).take (n + 1) = (l.drop a).take n ++ [l[a + n]] := by
  rw [List.take_add_one, List.getElem?_drop]
  simp [List.getElem?_eq_getElem h]

theorem from_le_inner_spec (bs : Slice U8) (off i : Usize) (w : U64) (k : Usize)
    (hk : k.val ≤ 8) (hw : w.val < 256 ^ k.val) (hb : off.val + 8 * i.val + 8 ≤ bs.length) :
    mont.limbs_from_le_loop0_loop0 bs off i w k ⦃ res =>
      res.val = w.val * 256 ^ (8 - k.val) + leU8 ((bs.val.drop (off.val + 8 * i.val)).take (8 - k.val)) ⦄ := by
  unfold mont.limbs_from_le_loop0_loop0
  split
  · have hk8 : k.val < 8 := by scalar_tac
    have hw' : w.val * 256 < 256 ^ (k.val + 1) := by rw [pow_succ]; omega
    have h64 : 256 ^ (k.val + 1) ≤ 2 ^ 64 := by
      calc 256 ^ (k.val + 1) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ 64 := by norm_num
    step*
    have hn : 8 - k.val = (8 - k1.val) + 1 := by scalar_tac
    have hidx : off.val + 8 * i.val + (8 - k1.val) < bs.val.length := by scalar_tac
    have hi5 : i5.val = off.val + 8 * i.val + (8 - k1.val) := by scalar_tac
    have hi7 : i7.val = ((bs.val)[off.val + 8 * i.val + (8 - k1.val)]'hidx).val := by
      rw [i7_post, UScalar.cast_val_eq, i6_post]
      simp only [hi5, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have hlen : ((bs.val.drop (off.val + 8 * i.val)).take (8 - k1.val)).length = 8 - k1.val := by
      simp; scalar_tac
    rw [res_post, hn, take_succ_drop _ _ _ hidx, leU8_append, w1_post, i1_post, hi7, hlen]
    simp only [leU8, Nat.mul_zero, Nat.add_zero, pow_succ]
    ring
  · have : k.val = 8 := by scalar_tac
    simp [this, leU8]
termination_by 8 - k.val
decreasing_by scalar_decr_tac

theorem take_drop_split (l : List U8) (a n : Nat) :
    (l.drop a).take (8 * (n + 1)) = (l.drop a).take 8 ++ (l.drop (a + 8)).take (8 * n) := by
  rw [show 8 * (n + 1) = 8 + 8 * n by ring, List.take_add, List.drop_drop]

theorem from_le_outer_spec {N : Usize} (bs : Slice U8) (off : Usize) (r : Std.Array U64 N) (i : Usize)
    (hi : i.val ≤ N.val) (hb : off.val + 8 * N.val ≤ bs.length) :
    mont.limbs_from_le_loop0 bs off r i ⦃ res =>
      limbsVal res.val = limbsVal (r.val.take i.val) +
        2 ^ (64 * i.val) * leU8 ((bs.val.drop (off.val + 8 * i.val)).take (8 * (N.val - i.val))) ⦄ := by
  unfold mont.limbs_from_le_loop0
  split
  · have hiN : i.val < N.val := by scalar_tac
    step with from_le_inner_spec bs off i 0#u64 0#usize (by simp) (by simp) (by scalar_tac) as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step with from_le_outer_spec bs off a i1 (by scalar_tac) hb as ⟨res, hres⟩
    have hr : i.val < r.val.length := by simp; exact hiN
    rw [hres, ha, Std.Array.set_val_eq, hi1, limbsVal_take_succ_set _ _ _ hr, hw]
    have hn : N.val - i.val = (N.val - (i.val + 1)) + 1 := by omega
    rw [hn, take_drop_split, leU8_append]
    have hlen : ((bs.val.drop (off.val + 8 * i.val)).take 8).length = 8 := by simp; scalar_tac
    rw [hlen, show off.val + 8 * i.val + 8 = off.val + 8 * (i.val + 1) by ring, pow_step]
    simp
    ring
  · have hN : i.val = N.val := by scalar_tac
    simp [hN, List.take_of_length_le, leU8]
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- The `N` limbs of the little-endian integer at `bs[off .. off + 8N]`. -/
@[step] theorem limbs_from_le_spec (N : Usize) (bs : Slice U8) (off : Usize)
    (hb : off.val + 8 * N.val ≤ bs.length) :
    mont.limbs_from_le N bs off ⦃ r => limbsVal r.val = leU8 ((bs.val.drop off.val).take (8 * N.val)) ⦄ := by
  unfold mont.limbs_from_le
  step with from_le_outer_spec bs off (Std.Array.repeat N 0#u64) 0#usize (by simp) hb as ⟨r, hr⟩
  simpa using hr

theorem beU8_foldl (acc : Nat) (l : List U8) :
    l.foldl (fun acc b => 256 * acc + b.val) acc = acc * 256 ^ l.length + beU8 l := by
  induction l generalizing acc with
  | nil => simp [beU8]
  | cons x l ih =>
    simp only [List.foldl_cons, beU8, List.length_cons]
    rw [ih, ih (256 * 0 + x.val)]; ring

theorem beU8_cons (x : U8) (l : List U8) : beU8 (x :: l) = x.val * 256 ^ l.length + beU8 l := by
  unfold beU8; rw [List.foldl_cons, beU8_foldl]; simp; rfl

theorem beU8_append (l1 l2 : List U8) : beU8 (l1 ++ l2) = beU8 l1 * 256 ^ l2.length + beU8 l2 := by
  unfold beU8; rw [List.foldl_append, beU8_foldl]; rfl

theorem from_be_inner_spec (N : Usize) (bs : Slice U8) (off i : Usize) (w : U64) (k : Usize)
    (hk : k.val ≤ 8) (hw : w.val < 256 ^ k.val) (hi : i.val < N.val)
    (hb : off.val + 8 * N.val ≤ bs.length) :
    mont.limbs_from_be_loop0_loop0 N bs off i w k ⦃ res =>
      res.val = w.val * 256 ^ (8 - k.val) +
        beU8 ((bs.val.drop (off.val + 8 * (N.val - 1 - i.val) + k.val)).take (8 - k.val)) ⦄ := by
  unfold mont.limbs_from_be_loop0_loop0
  split
  · have hk8 : k.val < 8 := by scalar_tac
    have hw' : w.val * 256 < 256 ^ (k.val + 1) := by rw [pow_succ]; omega
    have h64 : 256 ^ (k.val + 1) ≤ 2 ^ 64 := by
      calc 256 ^ (k.val + 1) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ 64 := by norm_num
    step*
    have hn : 8 - k.val = (8 - k1.val) + 1 := by scalar_tac
    have hidx : off.val + 8 * (N.val - 1 - i.val) + k.val < bs.val.length := by
      have : N.val - 1 - i.val + 1 ≤ N.val := by omega
      scalar_tac
    have hi6 : i6.val = off.val + 8 * (N.val - 1 - i.val) + k.val := by scalar_tac
    have hi8 : i8.val = ((bs.val)[off.val + 8 * (N.val - 1 - i.val) + k.val]'hidx).val := by
      rw [i8_post, UScalar.cast_val_eq, i7_post]
      simp only [hi6, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [res_post]
    rw [hn]
    rw [List.drop_eq_getElem_cons hidx, List.take_succ_cons, beU8_cons, w1_post, i1_post, hi8, k1_post,
      ← Nat.add_assoc]
    have hlen : ((bs.val.drop (off.val + 8 * (N.val - 1 - i.val) + k.val + 1)).take (8 - k1.val)).length
        = 8 - k1.val := by simp; scalar_tac
    rw [k1_post] at hlen
    rw [hlen, pow_succ]
    ring
  · have : k.val = 8 := by scalar_tac
    simp [this, beU8]
termination_by 8 - k.val
decreasing_by scalar_decr_tac

theorem from_be_outer_spec {N : Usize} (bs : Slice U8) (off : Usize) (r : Std.Array U64 N) (i : Usize)
    (hi : i.val ≤ N.val) (hb : off.val + 8 * N.val ≤ bs.length) :
    mont.limbs_from_be_loop0 bs off r i ⦃ res =>
      limbsVal res.val = limbsVal (r.val.take i.val) +
        2 ^ (64 * i.val) * beU8 ((bs.val.drop off.val).take (8 * (N.val - i.val))) ⦄ := by
  unfold mont.limbs_from_be_loop0
  split
  · have hiN : i.val < N.val := by scalar_tac
    step with from_be_inner_spec N bs off i 0#u64 0#usize (by simp) (by simp) hiN hb as ⟨w, hw⟩
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step with from_be_outer_spec bs off a i1 (by scalar_tac) hb as ⟨res, hres⟩
    have hr : i.val < r.val.length := by simp; exact hiN
    rw [hres, ha, Std.Array.set_val_eq, hi1, limbsVal_take_succ_set _ _ _ hr, hw]
    have hn : 8 * (N.val - i.val) = 8 * (N.val - (i.val + 1)) + 8 := by omega
    rw [hn, List.take_add, beU8_append, List.drop_drop]
    have hlen : ((bs.val.drop (off.val + 8 * (N.val - (i.val + 1)))).take 8).length = 8 := by
      simp; scalar_tac
    rw [hlen, pow_step, show N.val - 1 - i.val = N.val - (i.val + 1) by omega]
    simp
    ring
  · have hN : i.val = N.val := by scalar_tac
    simp [hN, List.take_of_length_le, beU8]
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- The `N` limbs of the big-endian integer at `bs[off .. off + 8N]`. -/
@[step] theorem limbs_from_be_spec (N : Usize) (bs : Slice U8) (off : Usize)
    (hb : off.val + 8 * N.val ≤ bs.length) :
    mont.limbs_from_be N bs off ⦃ r => limbsVal r.val = beU8 ((bs.val.drop off.val).take (8 * N.val)) ⦄ := by
  unfold mont.limbs_from_be
  step with from_be_outer_spec bs off (Std.Array.repeat N 0#u64) 0#usize (by simp) hb as ⟨r, hr⟩
  simpa using hr

theorem set_split (l : List U8) (j : Nat) (x : U8) (hj : j < l.length) :
    l.set j x = l.take j ++ [x] ++ l.drop (j + 1) := by
  simp [List.set_eq_take_append_cons_drop, hj]

theorem to_le_inner_spec (out : Slice U8) (off i : Usize) (w : U64) (k : Usize)
    (hk : k.val ≤ 8) (hb : off.val + 8 * i.val + 8 ≤ out.length) :
    mont.limbs_to_le_loop0_loop0 out off i w k ⦃ res =>
      ∃ seg : List U8, seg.length = 8 - k.val ∧ leU8 seg = w.val % 256 ^ (8 - k.val) ∧
        res.val = out.val.take (off.val + 8 * i.val + k.val) ++ seg ++
          out.val.drop (off.val + 8 * i.val + 8) ⦄ := by
  unfold mont.limbs_to_le_loop0_loop0
  split
  · have hk8 : k.val < 8 := by scalar_tac
    step*
    have hlen := res_post
    have hval := res_post1
    have hres := res_post2
    have hidx : off.val + 8 * i.val + k.val < out.val.length := by scalar_tac
    have hi4 : i4.val = off.val + 8 * i.val + k.val := by scalar_tac
    refine ⟨i5 :: seg, ?_, ?_, ?_⟩
    · simp [hlen]; scalar_tac
    · have hn : 8 - k.val = (8 - k1.val) + 1 := by scalar_tac
      rw [hn, leU8, hval, w1_post, i5_post, UScalar.cast_val_eq, i1_post]
      simp only [UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show w.val % 256 < 2 ^ 8 by omega), pow_succ, Nat.mul_comm _ 256,
        Nat.mod_mul]
    · rw [hres, s_post, Slice.set_val_eq, hi4, k1_post, set_split _ _ _ hidx]
      generalize hj : off.val + 8 * i.val + k.val = j at *
      obtain ⟨d, hd⟩ : ∃ d, off.val + 8 * i.val + 8 = j + 1 + d := ⟨7 - k.val, by omega⟩
      rw [hd, ← Nat.add_assoc, show off.val + 8 * i.val + k.val + 1 = j + 1 by omega]
      have hA : (out.val.take j).length = j := by simp; omega
      have e1 : (out.val.take j ++ [i5] ++ out.val.drop (j + 1)).take (j + 1) = out.val.take j ++ [i5] := by
        rw [List.append_assoc, show j + 1 = (out.val.take j).length + 1 by omega,
          List.take_length_add_append]; simp
      have e2 : (out.val.take j ++ [i5] ++ out.val.drop (j + 1)).drop (j + 1 + d) =
          out.val.drop (j + 1 + d) := by
        rw [List.append_assoc, show j + 1 + d = (out.val.take j).length + (1 + d) by omega,
          List.drop_length_add_append]
        simp [List.drop_drop]; congr 1; omega
      rw [e1, e2]; simp
  · have : k.val = 8 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨[], by simp [this], by simp [this, leU8, Nat.mod_one], ?_⟩
    simp [this]
termination_by 8 - k.val
decreasing_by scalar_decr_tac

theorem to_le_outer_spec {N : Usize} (a : Std.Array U64 N) (out : Slice U8) (off i : Usize)
    (hi : i.val ≤ N.val) (hb : off.val + 8 * N.val ≤ out.length) :
    mont.limbs_to_le_loop0 a out off i ⦃ res =>
      ∃ seg : List U8, seg.length = 8 * (N.val - i.val) ∧ leU8 seg = limbsVal (a.val.drop i.val) ∧
        res.val = out.val.take (off.val + 8 * i.val) ++ seg ++ out.val.drop (off.val + 8 * N.val) ⦄ := by
  unfold mont.limbs_to_le_loop0
  split
  · have hiN : i.val < N.val := by scalar_tac
    step as ⟨w, hw⟩
    step with to_le_inner_spec out off i w 0#usize (by simp) (by scalar_tac) as ⟨out1, seg1, h1len, h1val, h1⟩
    step as ⟨i1, hi1⟩
    have hlen1 : out1.length = out.length := by
      have := congrArg List.length h1; simp at this; simp [h1len] at this; scalar_tac
    step with to_le_outer_spec a out1 off i1 (by scalar_tac) (by rw [hlen1]; exact hb)
      as ⟨res, seg2, h2len, h2val, h2⟩
    refine ⟨seg1 ++ seg2, ?_, ?_, ?_⟩
    · simp [h1len, h2len, hi1]; omega
    · rw [leU8_append, h1len, h1val, h2val, hi1, limbsVal_drop a.val i.val (by simp; exact hiN), ← hw]
      have : w.val % 256 ^ 8 = w.val := Nat.mod_eq_of_lt (by scalar_tac)
      rw [this]; norm_num
    · rw [h2, hi1, h1]
      have hA : (out.val.take (off.val + 8 * i.val)).length = off.val + 8 * i.val := by simp; scalar_tac
      generalize out.val.take (off.val + 8 * i.val) = A at *
      have e1 : (A ++ seg1 ++ out.val.drop (off.val + 8 * i.val + 8)).take (off.val + 8 * (i.val + 1))
          = A ++ seg1 := by
        apply List.take_left'; simp [hA, h1len]; ring
      have e2 : (A ++ seg1 ++ out.val.drop (off.val + 8 * i.val + 8)).drop (off.val + 8 * N.val)
          = out.val.drop (off.val + 8 * N.val) := by
        obtain ⟨d, hd⟩ : ∃ d, off.val + 8 * N.val = (A ++ seg1).length + d :=
          ⟨8 * (N.val - i.val - 1), by simp [hA, h1len]; omega⟩
        rw [hd, List.drop_length_add_append, List.drop_drop]
        congr 1; simp [hA, h1len]
      rw [e1, e2]; simp
  · have hN : i.val = N.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨[], by simp [hN], by simp [hN, leU8, List.drop_of_length_le], ?_⟩
    simp [hN]
termination_by N.val - i.val
decreasing_by scalar_decr_tac

/-- `limbs_to_le` writes the little-endian octets of the limbs' value at `out[off .. off + 8N]` and
    leaves the rest of `out` unchanged. -/
@[step] theorem limbs_to_le_spec {N : Usize} (a : Std.Array U64 N) (out : Slice U8) (off : Usize)
    (hb : off.val + 8 * N.val ≤ out.length) :
    mont.limbs_to_le a out off ⦃ res =>
      ∃ seg : List U8, seg.length = 8 * N.val ∧ leU8 seg = limbsVal a.val ∧
        res.val = out.val.take off.val ++ seg ++ out.val.drop (off.val + 8 * N.val) ⦄ := by
  unfold mont.limbs_to_le
  step with to_le_outer_spec a out off 0#usize (by simp) hb as ⟨res, seg, h1, h2, h3⟩
  exact ⟨seg, by simpa using h1, by simpa using h2, by simpa using h3⟩

end Refines.JamCryptoField
