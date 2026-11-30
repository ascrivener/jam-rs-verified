import Generated.JamBlock.Funs
import Bridge.JamBlockSerialize
import Spec.StateSerialize
import Refines.JamCodec

/-! # State serialization $T(\sigma)$ (`crates/jam-block/src/serialize.rs`): the components

Each component of `JAM.State.serializeList` that the Rust computes, proved equal to jam-lean's
under the bridges: the state keys, then the encoders. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Serialize

open jam_block.serialize Bridge Spec.StateSerialize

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

end Refines.JamBlock.Serialize
