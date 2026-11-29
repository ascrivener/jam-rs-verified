import Refines.JamBandersnatch.Decode

/-! # Octet-vector helpers (`crates/jam-bandersnatch/src/bytes.rs`)

Appending to a `Vec<u8>` needs the new length to fit a `usize` (Aeneas models `Vec::push` as
failing otherwise); the hypotheses `v.length + … ≤ Usize.max` say so. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBandersnatch

open jam_bandersnatch Refines.JamCryptoField Bridge

theorem push_all_loop_spec (v : alloc.vec.Vec U8) (s : Slice U8) (i : Usize)
    (hi : i.val ≤ s.length) (hlen : v.length + (s.length - i.val) ≤ Usize.max) :
    bytes.push_all_loop v s i ⦃ r => r.val = v.val ++ s.val.drop i.val ⦄ := by
  unfold bytes.push_all_loop
  simp only
  split
  · step as ⟨b, hb⟩
    step as ⟨v1, hv1⟩
    step as ⟨i3, hi3⟩
    step with push_all_loop_spec v1 s i3 (by scalar_tac) (by simp [hv1]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hv1, hi3, List.drop_eq_getElem_cons (show i.val < s.val.length by scalar_tac)]
    simp [hb]
  · have : i.val = s.length := by scalar_tac
    simp [this, List.drop_of_length_le]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

/-- `push_all v s` appends the octets of `s`. -/
@[step] theorem push_all_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.length + s.length ≤ Usize.max) :
    bytes.push_all v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold bytes.push_all
  step with push_all_loop_spec v s 0#usize (by simp) (by simpa using hlen) as ⟨r, hr⟩
  simpa using hr

theorem push_u64_loop_spec (v : alloc.vec.Vec U8) (w : U64) (i : I32)
    (hi0 : 0 ≤ i.val) (hi : i.val ≤ 8) (hlen : v.length + (8 - i.val.toNat) ≤ Usize.max) :
    bytes.push_u64_le_loop v w i ⦃ r =>
      r.val.map (fun b => UInt8.ofNat b.val) =
        v.val.map (fun b => UInt8.ofNat b.val) ++ JamCrypto.Modular.natToLE (8 - i.val.toNat) w.val ∧
      r.length ≤ v.length + (8 - i.val.toNat) ⦄ := by
  unfold bytes.push_u64_le_loop
  split
  · have hi8 : i.val < 8 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨v1, hv1⟩
    · scalar_tac
    step as ⟨w1, hw1⟩
    step as ⟨i3, hi3⟩
    have hi3' : i3.val.toNat = i.val.toNat + 1 := by scalar_tac
    have hl1 : v1.length = v.length + 1 := by simp [hv1]
    have hb3 : v1.length + (8 - i3.val.toNat) ≤ Usize.max := by rw [hl1, hi3']; omega
    step with push_u64_loop_spec v1 w1 i3 (by scalar_tac) (by scalar_tac) hb3
      as ⟨r, hr, hrl⟩
    rw [hi3'] at hr hrl
    refine ⟨?_, by rw [hl1] at hrl; omega⟩
    rw [hr, hv1, show 8 - i.val.toNat = (8 - (i.val.toNat + 1)) + 1 by omega,
      Spec.Bandersnatch.natToLE_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    congr 2
    · rw [hi2, UScalar.cast_val_eq, hi1]; simp
    · rw [hw1]
  · have : 8 - i.val.toNat = 0 := by scalar_tac
    simp [this, Spec.Bandersnatch.natToLE_zero]
termination_by 8 - i.val.toNat
decreasing_by simp at *; omega

/-- `push_u64_le v n` appends enc_64(n), jam-lean's `natToLE 8 n`. -/
@[step] theorem push_u64_le_spec (v : alloc.vec.Vec U8) (n : U64) (hlen : v.length + 8 ≤ Usize.max) :
    bytes.push_u64_le v n ⦃ r =>
      r.val.map (fun b => UInt8.ofNat b.val) =
        v.val.map (fun b => UInt8.ofNat b.val) ++ JamCrypto.Modular.natToLE 8 n.val ∧
      r.length ≤ v.length + 8 ⦄ := by
  unfold bytes.push_u64_le
  step with push_u64_loop_spec v n 0#i32 (by simp) (by simp) (by simpa using hlen) as ⟨r, hr, hrl⟩
  simpa using And.intro hr hrl

end Refines.JamBandersnatch
