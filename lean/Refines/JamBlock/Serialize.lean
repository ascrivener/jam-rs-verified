import Generated.JamBlock.Funs
import Bridge.JamBlockSerialize
import Spec.StateSerialize
import Refines.JamCodec

/-! # State serialization $T(\sigma)$ (`crates/jam-block/src/serialize.rs`): the components

Each component of `JAM.State.serializeList` that the Rust computes, proved equal to jam-lean's
under the bridges: the state keys, then the encoders. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Serialize

open jam_block.serialize Bridge Bridge.Account Spec.StateSerialize

theorem ofNat_u8_cast_and (x : U32) :
    UInt8.ofNat (UScalar.cast .U8 (x &&& 255#u32)).val = UInt8.ofNat (x.val % 256) := by
  congr 1
  rw [UScalar.cast_val_eq]
  have h : x.val &&& 255 = x.val % 256 := Nat.and_two_pow_sub_one_eq_mod x.val 8
  simp [UScalar.val_and, h]

@[step] theorem key_of_index_spec (i : U8) : key_of_index i ⦃ k => key31 k = JAM.Trie.keyOfIndex i.val ⦄ := by
  unfold key_of_index
  step as ⟨k, hk⟩
  simp only [key31, keyOfIndex_eq]
  show (k.val.map _) = _
  rw [hk, Std.Array.set_val_eq, Std.Array.repeat_val]
  simp [List.replicate_succ]

theorem shr_val (x : U32) (n : Nat) (y : U32) (h : y.val = x.val >>> n) : y.val = x.val / 2 ^ n := by
  rw [h, Nat.shiftRight_eq_div_pow]

@[step] theorem key_of_service_spec (i : U8) (s : U32) :
    key_of_service i s ⦃ k => key31 k = JAM.Trie.keyOfService i.val s.val ⦄ := by
  unfold key_of_service
  step*
  simp only [key31, keyOfService_eq]
  show (k5.val.map _) = _
  simp only [k5_post, k4_post, k3_post, k2_post, k1_post, Std.Array.set_val_eq, Std.Array.repeat_val]
  have h1 : i1 = s &&& 255#u32 := UScalar.eq_of_val_eq i1_post
  have h4 : i4 = i3 &&& 255#u32 := UScalar.eq_of_val_eq i4_post
  have h7 : i7 = i6 &&& 255#u32 := UScalar.eq_of_val_eq i7_post
  have h10 : i10 = i9 &&& 255#u32 := UScalar.eq_of_val_eq i10_post
  have e1 : UInt8.ofNat i2.val = UInt8.ofNat (s.val % 256) := by rw [i2_post, h1]; exact ofNat_u8_cast_and s
  have e2 : UInt8.ofNat i5.val = UInt8.ofNat (s.val / 256 % 256) := by
    rw [i5_post, h4, ofNat_u8_cast_and, i3_post]; simp [Nat.shiftRight_eq_div_pow]
  have e3 : UInt8.ofNat i8.val = UInt8.ofNat (s.val / 256 / 256 % 256) := by
    rw [i8_post, h7, ofNat_u8_cast_and, i6_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e4 : UInt8.ofNat i11.val = UInt8.ofNat (s.val / 256 / 256 / 256 % 256) := by
    rw [i11_post, h10, ofNat_u8_cast_and, i9_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  simp [List.replicate_succ, e1, e2, e3, e4]

theorem key_of_service_hash_loop_spec (a : Std.Array U8 27#usize) (k : Std.Array U8 31#usize) (j : Usize)
    (hj4 : 4 ≤ j.val) (hj : j.val ≤ 27) :
    key_of_service_hash_loop a k j ⦃ r => r.val = k.val.take (4 + j.val) ++ a.val.drop j.val ⦄ := by
  unfold key_of_service_hash_loop
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    step as ⟨k1, hk1⟩
    step as ⟨j1, hj1⟩
    step with key_of_service_hash_loop_spec a k1 j1 (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, hk1, Std.Array.set_val_eq, hj1, hi1, hx]
    have hk : k.val.length = 31 := by simp
    rw [show 4 + (j.val + 1) = (4 + j.val) + 1 by omega, List.take_succ_eq_append_getElem (by simp; scalar_tac)]
    rw [List.take_set_of_le (by omega), List.getElem_set_self]
    rw [List.drop_eq_getElem_cons (show j.val < a.val.length by simp; scalar_tac)]
    simp
  · simp only [WP.spec_ok]
    have : j.val = 27 := by scalar_tac
    rw [this, List.drop_eq_nil_of_le (by simp), List.append_nil, List.take_of_length_le (by simp)]
termination_by 27 - j.val
decreasing_by scalar_decr_tac

@[step] theorem key_of_service_hash_spec (s : U32) (a : jam_account.Key27) :
    key_of_service_hash s a ⦃ k => key31 k = JAM.Trie.keyOfServiceHash s.val (key27 a) ⦄ := by
  unfold key_of_service_hash
  step*
  have hl : (key27 a).length = 27 := by simp [key27]
  rw [keyOfServiceHash_eq _ _ (by omega)]
  step with key_of_service_hash_loop_spec a a1 4#usize (by simp) (by simp) as ⟨k8, k8_post⟩
  simp only [key31]
  show (k8.val.map _) = _
  rw [k8_post]
  simp only [a1_post, k7_post, k6_post, k5_post, k4_post, k3_post, k2_post, k1_post, Std.Array.set_val_eq,
    Std.Array.repeat_val]
  have h1 : i = s &&& 255#u32 := UScalar.eq_of_val_eq i_post
  have h4 : i4 = i3 &&& 255#u32 := UScalar.eq_of_val_eq i4_post
  have h8 : i8 = i7 &&& 255#u32 := UScalar.eq_of_val_eq i8_post
  have h12 : i12 = i11 &&& 255#u32 := UScalar.eq_of_val_eq i12_post
  have e1 : UInt8.ofNat i1.val = UInt8.ofNat (s.val % 256) := by rw [i1_post, h1]; exact ofNat_u8_cast_and s
  have e2 : UInt8.ofNat i5.val = UInt8.ofNat (s.val / 256 % 256) := by
    rw [i5_post, h4, ofNat_u8_cast_and, i3_post]; simp [Nat.shiftRight_eq_div_pow]
  have e3 : UInt8.ofNat i9.val = UInt8.ofNat (s.val / 256 / 256 % 256) := by
    rw [i9_post, h8, ofNat_u8_cast_and, i7_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have e4 : UInt8.ofNat i13.val = UInt8.ofNat (s.val / 256 / 256 / 256 % 256) := by
    rw [i13_post, h12, ofNat_u8_cast_and, i11_post]; simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hd : (key27 a).drop 4 = (a.val.drop 4).map (fun b => UInt8.ofNat b.val) := by simp [key27, List.map_drop]
  rw [hd, List.take_of_length_le (l := (a.val.drop 4).map (fun b => UInt8.ofNat b.val)) (by simp)]
  simp [List.replicate_succ, e1, e2, e3, e4, i2_post, i6_post, i10_post, i14_post, key27, List.map_drop]
  rw [List.drop_eq_getElem_cons (by simp)]; simp

end Refines.JamBlock.Serialize
