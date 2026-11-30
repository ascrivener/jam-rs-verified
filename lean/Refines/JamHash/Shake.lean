import Refines.JamHash.Keccak
import Spec.Shake128
import Bridge.Bytes

/-! # SHAKE128: the Rust `jam_hash::shake` equals jam-lean's `JamCrypto.Ring.shake128`

`shake128_spec`: for every input and output length, the Rust `shake128` returns, without
panicking, jam-lean's SHAKE128 octets. `shake_shake128Refines` restates it as
`Bridge.Shake128Refines` of the `Shake128` instance.

The absorbing phase reuses Keccak-f[1600] (`Refines.JamHash.Keccak.permute_spec`) and follows the
Keccak-256 proof with the rate 168; the squeezing phase follows jam-lean's nested loops
(`Spec.Shake128.sqOctet`, `sqBlock`). jam-lean is used only through `Spec.Shake128` and
`Spec.Keccak`. -/

open Aeneas Aeneas.Std Result jam_hash Bridge Refines.JamHash.Blake2b
open Refines.JamHash.Keccak (toU_at vec_set_eq permute_spec vec_repeat)

namespace Refines.JamHash.Shake

/-- The octets of a 168-octet block, as jam-lean reads them. -/
def octets168 (block : Std.Array U8 168#usize) (L : List UInt8) : Prop :=
  ∀ j (h : j < 168), L.getD j 0 = UInt8.ofNat (block.val[j]'(by simpa using h)).val

@[step]
theorem lane_spec (block : Std.Array U8 168#usize) (i : Usize) (hi : i.val < 21) (L : List UInt8)
    (hL : octets168 block L) :
    shake.lane block i ⦃ w => toU w = Spec.Keccak.laneOf L i.val ⦄ := by
  unfold shake.lane
  have hc : ∀ (x : U8) (i1 : Usize) (n : Nat) (hn : i1.val = n) (hn' : n < 168)
      (hx : x = block.val[i1.val]'(by simp; omega)), toU (UScalar.cast .U64 x) = (L.getD n 0).toUInt64 := by
    intro x i1 n hn hn' hx
    rw [toU_cast, hL n hn', hx]; simp [hn]
  step*
  simp only [Spec.Keccak.laneOf, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.foldr_cons,
    List.foldr_nil]
  rw [toU_or, toU_of_shl8 i27_post1, toU_of_or w6_post1, toU_of_shl8 i23_post1, toU_of_or w5_post1,
    toU_of_shl8 i19_post1, toU_of_or w4_post1, toU_of_shl8 i15_post1, toU_of_or w3_post1,
    toU_of_shl8 i11_post1, toU_of_or w2_post1, toU_of_shl8 i7_post1, toU_of_or w1_post1,
    toU_of_shl8 i3_post1, w_post, i6_post, i10_post, i14_post, i18_post, i22_post, i26_post, i29_post,
    hc i2 i1 (8 * i.val + 7) (by omega) (by omega) i2_post,
    hc i5 i4 (8 * i.val + 6) (by omega) (by omega) i5_post,
    hc i9 i8 (8 * i.val + 5) (by omega) (by omega) i9_post,
    hc i13 i12 (8 * i.val + 4) (by omega) (by omega) i13_post,
    hc i17 i16 (8 * i.val + 3) (by omega) (by omega) i17_post,
    hc i21 i20 (8 * i.val + 2) (by omega) (by omega) i21_post,
    hc i25 i24 (8 * i.val + 1) (by omega) (by omega) i25_post,
    hc i28 o (8 * i.val + 0) (by omega) (by omega) i28_post]
  simp

theorem RATE_eq : shake.RATE = 168#usize := by unfold shake.RATE; rfl

theorem RATE_val : shake.RATE.val = 168 := by rw [RATE_eq]; rfl

theorem absorb_loop_spec (a : Std.Array U64 25#usize) (block : Std.Array U8 168#usize) (L : List UInt8)
    (hL : octets168 block L) (i : Usize) (hi : i.val ≤ 21) :
    shake.absorb_loop a block i ⦃ a' =>
      vec a' = (List.range' i.val (21 - i.val)).foldl
        (fun a k => a.setIfInBounds k (a[k]! ^^^ Spec.Keccak.laneOf L k)) (vec a) ⦄ := by
  unfold shake.absorb_loop
  step as ⟨i1, hi1⟩
  have h21 : i1.val = 21 := by rw [hi1, RATE_val]
  split
  · step with lane_spec block i (by scalar_tac) L hL as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, hi4'⟩
    step as ⟨a1, ha1⟩
    step as ⟨i5, hi5⟩
    step with absorb_loop_spec a1 block L hL i5 (by scalar_tac) as ⟨a', ha'⟩
    have hi25 : i.val < 25 := by scalar_tac
    rw [ha', ha1, vec_set_eq _ _ _ (by scalar_tac), show i5.val = i.val + 1 by scalar_tac,
      show 21 - i.val = (21 - (i.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons,
      toU_of_xor hi4', hi2, toU_at a i i3 i.val rfl hi25 hi3, getElem!_pos (vec a) i.val hi25]
  · rw [WP.spec_ok]
    simp [show 21 - i.val = 0 by scalar_tac]
termination_by 21 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem absorb_spec (a : Std.Array U64 25#usize) (block : Std.Array U8 168#usize) (L : List UInt8)
    (hL : octets168 block L) :
    shake.absorb a block ⦃ a' => vec a' = Spec.Shake128.absorbV (vec a) L ⦄ := by
  unfold shake.absorb
  step with absorb_loop_spec a block L hL 0#usize (by simp) as ⟨a1, ha1⟩
  step with permute_spec a1 as ⟨a', ha'⟩
  rw [ha', ha1, Spec.Shake128.absorbV, List.range_eq_range']
  rfl

theorem full_block_loop_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 168#usize) (j : Usize)
    (hlo : lo.val + 168 ≤ msg.length) (hj : j.val ≤ 168) :
    shake.full_block_loop msg lo b j ⦃ b' =>
      ∀ k, k < 168 → b'.val.getD k 0#u8 = if k < j.val then b.val.getD k 0#u8 else msg.val.getD (lo.val + k) 0#u8 ⦄ := by
  unfold shake.full_block_loop
  split
  · rename_i hR
    have hj136 : j.val < 168 := by have := RATE_val; scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with full_block_loop_spec msg lo a j1 hlo (by scalar_tac) as ⟨b', hb'⟩
    rename_i k hk
    rw [hb' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
        simp only [hi]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    have : k < j.val := by have := RATE_val; scalar_tac
    simp [this]
termination_by 168 - j.val
decreasing_by scalar_decr_tac

/-- The octets of the message, as jam-lean's `msg.toList`. -/
abbrev mOctets (msg : Slice U8) : List UInt8 := msg.val.map fun b => UInt8.ofNat b.val

theorem getD_mOctets (msg : Slice U8) (n : Nat) :
    (mOctets msg).getD n 0 = UInt8.ofNat (msg.val.getD n 0#u8).val := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases msg.val[n]? <;> rfl

@[step]
theorem full_block_spec (msg : Slice U8) (lo : Usize) (hlo : lo.val + 168 ≤ msg.length) :
    shake.full_block msg lo ⦃ b => octets168 b (((mOctets msg).drop lo.val).take 168) ⦄ := by
  unfold shake.full_block
  step with full_block_loop_spec msg lo (Std.Array.repeat 168#usize 0#u8) 0#usize hlo (by simp) as ⟨b, hb⟩
  intro j hj
  have := hb j hj
  rw [ite_eq_right (by simp)] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    getD_mOctets, ← this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

theorem last_block_loop_spec (msg : Slice U8) (lo : Usize) (b : Std.Array U8 168#usize) (rest j : Usize)
    (hrest : lo.val + rest.val = msg.length) (hr : rest.val < 168) (hj : j.val ≤ rest.val)
    (hb : ∀ k, j.val ≤ k → b.val.getD k 0#u8 = 0#u8) :
    shake.last_block_loop msg lo b rest j ⦃ b' =>
      ∀ k, k < 168 → b'.val.getD k 0#u8 = if k < j.val then b.val.getD k 0#u8 else msg.val.getD (lo.val + k) 0#u8 ⦄ := by
  unfold shake.last_block_loop
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨j1, hj1⟩
    step with last_block_loop_spec msg lo a rest j1 hrest hr (by scalar_tac) (by
        intro k hk
        rw [ha]; simp only [Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
        exact hb k (by scalar_tac)) as ⟨b', hb'⟩
    rename_i k hk
    rw [hb' k hk]
    by_cases hkj : k < j.val
    · simp only [show k < j1.val by scalar_tac, hkj, ite_true, ha, Std.Array.set_val_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by scalar_tac), ← List.getD_eq_getElem?_getD]
    · by_cases hkj' : k = j.val
      · subst hkj'
        simp only [show j.val < j1.val by scalar_tac, hkj, ite_true, ite_false, ha, Std.Array.set_val_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; scalar_tac), Option.getD_some, hi1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac), Option.getD_some]
        simp only [hi]
      · simp only [show ¬ k < j1.val by scalar_tac, hkj, ite_false]
  · rw [WP.spec_ok]
    intro k hk
    split
    · rfl
    · have : msg.length ≤ lo.val + k := by scalar_tac
      rw [List.getD_eq_getElem?_getD (l := msg.val), List.getElem?_eq_none (by simpa using this)]
      simp only [Option.getD_none]
      exact hb k (by scalar_tac)
termination_by rest.val - j.val
decreasing_by scalar_decr_tac

/-- jam-lean's padded last block: the remaining octets, the domain octet, zeros, and `0x80` ORed into
    the final octet. -/
abbrev padded (rest : List UInt8) (domain : UInt8) : List UInt8 :=
  (rest ++ [domain] ++ List.replicate (168 - rest.length - 1) 0).set (168 - 1)
    ((if rest.length = 168 - 1 then domain else 0) ||| 0x80)

theorem ofNat_val_eq (x : U8) : UInt8.ofNat x.val = UInt8.ofBitVec x.bv := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat_of_lt' (show x.val < 256 by scalar_tac)]
  rfl

theorem ofNat_or (x y : U8) : UInt8.ofNat (x ||| y).val = UInt8.ofNat x.val ||| UInt8.ofNat y.val := by
  rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]; rfl

theorem padded_getD (R : List UInt8) (d : UInt8) (k : Nat) (hr : R.length < 168) (hk : k < 168) :
    (padded R d).getD k 0 =
      if k = 167 then ((if R.length = 167 then d else 0) ||| 0x80)
      else if k < R.length then R.getD k 0 else if k = R.length then d else 0 := by
  simp only [padded, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h135 : k = 167
  · subst h135; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      ite_true]
    rw [if_pos (by omega)]; rfl
  · simp only [show ¬ 168 - 1 = k by omega, h135, ite_false]
    rw [List.getElem?_append, List.getElem?_append]
    split_ifs <;> simp_all [List.getElem?_replicate]
    all_goals first | (exfalso; omega) | (rw [if_pos (by omega)]; rfl)

theorem getD_set (b : Std.Array U8 168#usize) (i : Usize) (v : U8) (k : Nat) (hi : i.val < 168) :
    (b.set i v).val.getD k 0#u8 = if i.val = k then v else b.val.getD k 0#u8 := by
  rw [Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i h; subst h; rw [if_pos (by simp; omega)]; rfl
  · rw [← List.getD_eq_getElem?_getD]

theorem msg_getD_out (msg : Slice U8) (n : Nat) (h : msg.length ≤ n) : msg.val.getD n 0#u8 = 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl

theorem getElem_eq_getD (b : Std.Array U8 168#usize) (k : Nat) (hk : k < 168) :
    b.val[k]'(by simp; omega) = b.val.getD k 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]

@[step]
theorem last_block_spec (msg : Slice U8) (lo : Usize) (hlo : lo.val ≤ msg.length)
    (hr : msg.length - lo.val < 168) :
    shake.last_block msg lo ⦃ b =>
      octets168 b (padded ((mOctets msg).drop lo.val) 0x1f) ⦄ := by
  unfold shake.last_block
  simp only
  step as ⟨rest, hrest⟩
  step with last_block_loop_spec msg lo (Std.Array.repeat 168#usize 0#u8) rest 0#usize (by scalar_tac)
    (by scalar_tac) (by simp) (fun k _ => getD_repeat _ _ _) as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  rw [RATE_eq]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, hi3'⟩
  step as ⟨b3, hb3⟩
  have hi1' : i1.val = 167 := by rw [hi1]
  have hrest' : rest.val < 168 := by scalar_tac
  intro k hk
  have hlen : msg.length = lo.val + rest.val := by scalar_tac
  have hR : ((mOctets msg).drop lo.val).length = rest.val := by
    rw [List.length_drop, List.length_map, show msg.val.length = msg.length from rfl]; omega
  have hb1' : ∀ k, k < 168 → b1.val.getD k 0#u8 = msg.val.getD (lo.val + k) 0#u8 := fun k hk => by
    rw [hb1 k hk, ite_eq_right (by simp)]
  have hgetb2 : ∀ k, k < 168 → b2.val.getD k 0#u8 =
      if rest.val = k then 31#u8 else msg.val.getD (lo.val + k) 0#u8 := fun k hk => by
    rw [hb2, getD_set _ _ _ _ hrest', hb1' k hk]
  rw [padded_getD _ _ _ (by rw [hR]; exact hrest') hk, hR, getElem_eq_getD _ _ hk, hb3,
    getD_set _ _ _ _ (by omega), hi1']
  by_cases h135 : k = 167
  · subst h135
    have hi3e : i3 = i2 ||| 128#u8 := UScalar.eq_of_val_eq hi3
    rw [if_pos rfl, if_pos rfl, hi3e, ofNat_or, hi2, getElem_eq_getD _ _ (by omega), hi1', hgetb2 167 (by omega)]
    by_cases hr135 : rest.val = 167
    · rw [if_pos hr135, if_pos hr135]; rfl
    · rw [if_neg hr135, if_neg hr135, msg_getD_out _ _ (by omega)]; rfl
  · rw [if_neg h135, if_neg (Ne.symm h135), hgetb2 k hk]
    by_cases hkr : k < rest.val
    · rw [if_pos hkr, if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, getD_mOctets]
    · rw [if_neg hkr]
      by_cases hkr' : k = rest.val
      · rw [if_pos hkr', if_pos hkr'.symm]; rfl
      · rw [if_neg hkr', if_neg (Ne.symm hkr'), msg_getD_out _ _ (by omega)]; rfl

theorem shake128_loop0_spec (msg : Slice U8) (a : Std.Array U64 25#usize) (full k : Usize)
    (hfull : 168 * full.val ≤ msg.length) (hk : k.val ≤ full.val) :
    shake.shake128_loop0 msg a full k ⦃ a' =>
      vec a' = (List.range' k.val (full.val - k.val)).foldl
        (fun a k => Spec.Shake128.absorbV a (((mOctets msg).drop (168 * k)).take 168)) (vec a) ⦄ := by
  unfold shake.shake128_loop0
  split
  · rw [RATE_eq]
    step as ⟨i, hi⟩
    step with full_block_spec msg i (by scalar_tac) as ⟨b, hb⟩
    step with absorb_spec a b _ hb as ⟨a1, ha1⟩
    step as ⟨k1, hk1⟩
    step with shake128_loop0_spec msg a1 full k1 hfull (by scalar_tac) as ⟨a', ha'⟩
    rw [ha', ha1, show k1.val = k.val + 1 by scalar_tac,
      show full.val - k.val = (full.val - (k.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons, hi]
  · rw [WP.spec_ok]
    simp [show full.val - k.val = 0 by scalar_tac]
termination_by full.val - k.val
decreasing_by scalar_decr_tac


/-- The squeeze's state lane `k / 8`, as jam-lean reads it from the array. -/
theorem lane_toArray (a : Std.Array U64 25#usize) (j : Nat) (hj : j < 25) :
    (vec a).toArray[j]! = (vec a)[j] := by
  rw [getElem!_pos (vec a).toArray j (by simpa using hj)]; rfl

theorem sq_inner_spec (n : Usize) (a : Std.Array U64 25#usize) (out : alloc.vec.Vec U8) (k : Usize)
    (hk : k.val ≤ 168) (hout : out.val.length ≤ n.val) :
    shake.shake128_loop1_loop0 n a out k ⦃ out' =>
      (bytes out').toArray = (List.range' k.val (168 - k.val)).foldl
        (Spec.Shake128.sqOctet n.val (vec a).toArray) (bytes out).toArray ∧ out'.val.length ≤ n.val ⦄ := by
  unfold shake.shake128_loop1_loop0
  rw [RATE_eq]
  split
  · rename_i hk168
    by_cases hlt : (alloc.vec.Vec.len out) < n
    · simp only [hlt, if_true]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, hi5'⟩
      step as ⟨i6, hi6⟩
      step as ⟨out1, hout1⟩
      step as ⟨k1, hk1⟩
      step with sq_inner_spec n a out1 k1 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨out', h1, h2⟩
      refine ⟨?_, h2⟩
      rw [h1, show k1.val = k.val + 1 by scalar_tac,
        show 168 - k.val = (168 - (k.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
      congr 1
      have hsz : ((bytes out).toArray).size < n.val := by simpa using hlt
      simp only [Spec.Shake128.sqOctet, hsz, if_true]
      rw [lane_toArray a (k.val / 8) (by omega), ← toU_at a i1 i2 (k.val / 8) (by scalar_tac) (by simp; omega) hi2]
      have hb := byte_eq i5 i2 i4.val (by scalar_tac) hi5'
      rw [show i4.val = 8 * (k.val % 8) by scalar_tac, ← hi6] at hb
      simp [hout1, bytes, hb]
    · simp only [hlt, if_false]
      step as ⟨k1, hk1⟩
      step with sq_inner_spec n a out k1 (by scalar_tac) hout as ⟨out', h1, h2⟩
      refine ⟨?_, h2⟩
      rw [h1, show k1.val = k.val + 1 by scalar_tac,
        show 168 - k.val = (168 - (k.val + 1)) + 1 by scalar_tac, List.range'_succ, List.foldl_cons]
      congr 1
      have hsz : ¬ ((bytes out).toArray).size < n.val := by simpa using hlt
      simp only [Spec.Shake128.sqOctet, hsz, if_false]
  · rw [WP.spec_ok]
    simp [show 168 - k.val = 0 by scalar_tac, hout]
termination_by 168 - k.val
decreasing_by all_goals scalar_decr_tac

theorem sq_outer_spec (n : Usize) (a : Std.Array U64 25#usize) (blocks : Usize) (out : alloc.vec.Vec U8)
    (s : Usize) (hs : s.val ≤ blocks.val) (hout : out.val.length ≤ n.val) :
    shake.shake128_loop1 n a blocks out s ⦃ out' =>
      (bytes out').toArray = ((List.range' s.val (blocks.val - s.val)).foldl
        (fun st _ => Spec.Shake128.sqBlock n.val st) ((vec a).toArray, (bytes out).toArray)).2 ⦄ := by
  unfold shake.shake128_loop1
  split
  · step with sq_inner_spec n a out 0#usize (by simp) hout as ⟨out1, h1, h2⟩
    have h1' : List.foldl (Spec.Shake128.sqOctet n.val (vec a).toArray) (bytes out).toArray (List.range 168) =
        (bytes out1).toArray := by
      rw [h1, List.range_eq_range']
    by_cases hlt : alloc.vec.Vec.len out1 < n
    · simp only [hlt, if_true]
      step with permute_spec a as ⟨a1, ha1⟩
      step as ⟨s1, hs1⟩
      step with sq_outer_spec n a1 blocks out1 s1 (by scalar_tac) h2 as ⟨out', h⟩
      have key : Spec.Shake128.sqBlock n.val ((vec a).toArray, (bytes out).toArray) =
          ((vec a1).toArray, (bytes out1).toArray) := by
        have hsz : ((bytes out1).toArray).size < n.val := by simpa using hlt
        simp only [Spec.Shake128.sqBlock, h1', hsz, if_true, ha1, Spec.Shake128.permute_toArray]
      rw [h, show s1.val = s.val + 1 by scalar_tac,
        show blocks.val - s.val = (blocks.val - (s.val + 1)) + 1 by scalar_tac, List.range'_succ,
        List.foldl_cons, key]
    · simp only [hlt, if_false]
      step as ⟨s1, hs1⟩
      step with sq_outer_spec n a blocks out1 s1 (by scalar_tac) h2 as ⟨out', h⟩
      have key : Spec.Shake128.sqBlock n.val ((vec a).toArray, (bytes out).toArray) =
          ((vec a).toArray, (bytes out1).toArray) := by
        have hsz : ¬ ((bytes out1).toArray).size < n.val := by simpa using hlt
        simp only [Spec.Shake128.sqBlock, h1', hsz, if_false]
      rw [h, show s1.val = s.val + 1 by scalar_tac,
        show blocks.val - s.val = (blocks.val - (s.val + 1)) + 1 by scalar_tac, List.range'_succ,
        List.foldl_cons, key]
  · rw [WP.spec_ok]
    simp [show blocks.val - s.val = 0 by scalar_tac]
termination_by blocks.val - s.val
decreasing_by all_goals scalar_decr_tac

theorem padded_length (R : List UInt8) (d : UInt8) (hr : R.length < 168) : (padded R d).length = 168 := by
  simp only [padded, List.length_set, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

set_option maxHeartbeats 2000000 in
/-- **SHAKE128**: for every input `msg` and output length `n`, the Rust `shake128` returns, without
    panicking, jam-lean's `JamCrypto.Ring.shake128 msg n`. No hypotheses. -/
theorem shake128_spec (msg : Slice U8) (n : Usize) :
    shake.shake128 msg n ⦃ v => bytes v = JamCrypto.Ring.shake128 (sbytes msg) n.val ⦄ := by
  unfold shake.shake128
  rw [RATE_eq]
  simp only
  step as ⟨full, hfull⟩
  step with shake128_loop0_spec msg _ full 0#usize (by scalar_tac) (by simp) as ⟨a1, ha1⟩
  step as ⟨i1, hi1⟩
  have hml : msg.len.val = msg.val.length := by simp
  have hlen : msg.val.length = 168 * full.val + msg.val.length % 168 := by
    have := Nat.div_add_mod msg.val.length 168; rw [hfull, hml]; omega
  have hmod : msg.val.length % 168 < 168 := Nat.mod_lt _ (by decide)
  have hrest : msg.length - i1.val < 168 := by
    show msg.val.length - i1.val < 168; rw [hi1]; omega
  step with last_block_spec msg i1 (by show i1.val ≤ msg.val.length; rw [hi1]; omega) hrest as ⟨b, hb⟩
  step with absorb_spec a1 b _ hb as ⟨a2, ha2⟩
  have hR : ((mOctets msg).drop i1.val).length < 168 := by
    rw [List.length_drop, List.length_map]; rw [hi1]; omega
  -- the state after absorbing, as jam-lean computes it
  have habs : JAM.Keccak.absorb
      ((List.range ((sbytes msg).length / 168)).foldl (fun (st : Array UInt64 × List UInt8) _ =>
        (JAM.Keccak.absorb st.1 (st.2.take 168), st.2.drop 168)) (Array.replicate 25 0, sbytes msg)).1
      (padded ((List.range ((sbytes msg).length / 168)).foldl (fun (st : Array UInt64 × List UInt8) _ =>
        (JAM.Keccak.absorb st.1 (st.2.take 168), st.2.drop 168)) (Array.replicate 25 0, sbytes msg)).2 0x1f) =
      (vec a2).toArray := by
    have hfl : (sbytes msg).length / 168 = full.val := by
      simp only [sbytes, List.length_map]; rw [hfull, hml]
    rw [hfl, Spec.Shake128.absorbAll_eq _ _ (by simp only [sbytes, List.length_map]; omega)]
    simp only
    rw [vec_repeat] at ha1
    have ha1' : List.foldl (fun A k => Spec.Shake128.absorbV A (List.take 168 (List.drop (168 * k) (sbytes msg))))
        (Vector.replicate 25 0) (List.range full.val) = vec a1 := by
      rw [ha1, List.range_eq_range']; rfl
    rw [ha1', show 168 * full.val = i1.val by rw [hi1], show sbytes msg = mOctets msg from rfl]
    rw [Spec.Shake128.absorb_toArray _ _ (padded_length _ _ hR), ha2]
  have finish : ∀ blocks : Usize, blocks.val = (n.val + 168 - 1) / 168 →
      shake.shake128_loop1 n a2 blocks (alloc.vec.Vec.new U8) 0#usize ⦃ v =>
        bytes v = JamCrypto.Ring.shake128 (sbytes msg) n.val ⦄ := by
    intro blocks hbl
    step with sq_outer_spec n a2 blocks (alloc.vec.Vec.new U8) 0#usize (by simp) (by simp) as ⟨v, hv⟩
    rw [Spec.Shake128.shake128_eq]
    simp only
    rw [habs, ← hbl, List.range_eq_range']
    have : bytes v = (bytes v).toArray.toList := rfl
    rw [this, hv]
    rfl
  step as ⟨i2, hi2⟩
  split
  · rename_i h0
    have hz : n.val % 168 = 0 := by rw [← hi2, h0]; rfl
    clear h0 hi2
    step as ⟨blocks, hbl⟩
    exact finish blocks (by omega)
  · rename_i h0
    have hz : n.val % 168 ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [hi2, h]; rfl))
    clear h0 hi2
    step as ⟨i3, hi3⟩
    step as ⟨blocks, hbl⟩
    exact finish blocks (by omega)

/-- The Rust `Shake` instance of `jam_hash::Shake128` satisfies `Bridge.Shake128Refines`: the witness
    that discharges that hypothesis by theorem (and shows it satisfiable). -/
theorem shake_shake128Refines : Shake128Refines shake.Shake.Insts.Jam_hashShake128.shake128 :=
  fun m n => exists_of_spec (shake128_spec m n)

end Refines.JamHash.Shake
