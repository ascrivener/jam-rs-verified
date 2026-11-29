import Refines.JamEd25519.Decode

/-! # Scalars modulo $L$ (`crates/jam-ed25519/src/scalar.rs`)

Plain (not Montgomery) integers on four limbs: $S$ read little-endian, the check $S < L$, and the
64-octet challenge digest reduced modulo $L$ by Horner's rule over its bits. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamEd25519

open jam_ed25519 Refines.JamCryptoField Bridge

theorem L_val : limbsVal scalar.L.val = JamCrypto.Ed25519.L := by
  rw [Spec.Ed25519.L_eq]; unfold scalar.L; simp [limbsVal, Std.Array.make]

theorem L_pos : 0 < JamCrypto.Ed25519.L := by rw [Spec.Ed25519.L_eq]; norm_num

theorem L_dbl : 2 * limbsVal scalar.L.val < 2 ^ (64 * (4#usize : Usize).val) := by
  rw [L_val, Spec.Ed25519.L_eq]; norm_num

@[step] theorem from_le_at_spec (bs : Slice U8) (off : Usize) (hb : off.val + 32 ≤ bs.length) :
    scalar.from_le_at bs off ⦃ r => limbsVal r.val = leU8 ((bs.val.drop off.val).take 32) ⦄ := by
  unfold scalar.from_le_at
  step with limbs_from_le_spec 4#usize bs off (by simpa using hb) as ⟨r, hr⟩
  simpa using hr

@[step] theorem is_reduced_spec (s : Std.Array U64 4#usize) :
    scalar.is_reduced s ⦃ b => b = decide (limbsVal s.val < JamCrypto.Ed25519.L) ⦄ := by
  unfold scalar.is_reduced
  step as ⟨b, hb⟩
  rw [hb, L_val]

theorem one_val : limbsVal (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]).val = 1 := by
  simp [limbsVal, Std.Array.make]

/-- The inner loop: bits $7 - j, \ldots, 0$ of `byte` shifted into the accumulator $A$. -/
theorem reduce_inner_spec (acc : Std.Array U64 4#usize) (byte : U8) (j : I32)
    (ha : limbsVal acc.val < JamCrypto.Ed25519.L) (hj0 : 0 ≤ j.val) (hj : j.val ≤ 8) :
    scalar.reduce_digest_loop0_loop0 (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) acc byte j
      ⦃ r => limbsVal r.val =
        (limbsVal acc.val * 2 ^ (8 - j.val.toNat) + byte.val % 2 ^ (8 - j.val.toNat)) % JamCrypto.Ed25519.L ⦄ := by
  unfold scalar.reduce_digest_loop0_loop0
  have hLp := L_pos
  split
  · have hj' : j.val < 8 := by scalar_tac
    step with add_mod_spec acc acc scalar.L L_dbl (by rw [L_val]; exact ha) (by rw [L_val]; exact ha)
      as ⟨acc1, hacc1⟩
    rw [L_val] at hacc1
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hsh : i1.val = byte.val / 2 ^ (7 - j.val.toNat) := by
      rw [hi1, Nat.shiftRight_eq_div_pow]; congr 2; scalar_tac
    have hbit : i2.val = byte.val / 2 ^ (7 - j.val.toNat) % 2 := by rw [hi2, hsh]
    have hacc1L : limbsVal acc1.val < JamCrypto.Ed25519.L := by rw [hacc1]; exact Nat.mod_lt _ hLp
    -- acc2 = (2A + bit) % L
    have hacc2 : (if i2 = 1#u8 then jam_crypto_field.limbs.add_mod acc1
        (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) scalar.L else ok acc1) ⦃ a =>
        limbsVal a.val = (limbsVal acc.val + limbsVal acc.val + i2.val) % JamCrypto.Ed25519.L ⦄ := by
      split
      · rename_i h1
        have hL1 : 1 < JamCrypto.Ed25519.L := by rw [Spec.Ed25519.L_eq]; norm_num
        step with add_mod_spec acc1 (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64] (by simp)) scalar.L L_dbl (by rw [L_val]; exact hacc1L)
          (by rw [L_val, one_val]; exact hL1) as ⟨a, ha2⟩
        rw [ha2, L_val, one_val, hacc1, h1]
        rw [show ((1#u8 : U8).val) = 1 from rfl, Nat.mod_add_mod]
      · rename_i h1
        have : i2.val = 0 := by
          have : i2.val < 2 := by rw [hi2]; exact Nat.mod_lt _ (by norm_num)
          rcases (show i2.val = 0 ∨ i2.val = 1 by omega) with h | h
          · exact h
          · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h1
        simp only [WP.spec_ok]; rw [hacc1, this]; simp
    apply Aeneas.Std.WP.spec_bind hacc2
    intro acc2 hacc2v
    step as ⟨j1, hj1⟩
    have hacc2L : limbsVal acc2.val < JamCrypto.Ed25519.L := by rw [hacc2v]; exact Nat.mod_lt _ hLp
    step with reduce_inner_spec acc2 byte j1 hacc2L (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, hacc2v]
    have hj1' : 8 - j1.val.toNat = 7 - j.val.toNat := by scalar_tac
    have hj8 : 8 - j.val.toNat = 7 - j.val.toNat + 1 := by scalar_tac
    rw [hj1', hj8, hbit]
    generalize 7 - j.val.toNat = m
    apply mod_eq_of_zmod
    have hsplit : byte.val % 2 ^ (m + 1) = byte.val / 2 ^ m % 2 * 2 ^ m + byte.val % 2 ^ m := by
      rw [Nat.mod_pow_succ, Nat.add_comm, Nat.mul_comm]
    rw [hsplit]
    push_cast [ZMod.natCast_mod]
    ring
  · have : 8 - j.val.toNat = 0 := by scalar_tac
    simp only [WP.spec_ok, this, pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    exact (Nat.mod_eq_of_lt ha).symm
termination_by 8 - j.val.toNat
decreasing_by all_goals (simp at *; omega)

theorem take_succ_getElem (l : List U8) (k : Nat) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk]; rfl

/-- The outer loop: octets $63 - i, \ldots, 0$ shifted into the accumulator $A$. -/
theorem reduce_outer_spec (h : Std.Array U8 64#usize) (acc : Std.Array U64 4#usize) (i : Usize)
    (ha : limbsVal acc.val < JamCrypto.Ed25519.L) (hi : i.val ≤ 64) :
    scalar.reduce_digest_loop0 h (Std.Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) acc i
      ⦃ r => limbsVal r.val =
        (limbsVal acc.val * 256 ^ (64 - i.val) + leU8 (h.val.take (64 - i.val))) % JamCrypto.Ed25519.L ⦄ := by
  unfold scalar.reduce_digest_loop0
  have hLp := L_pos
  split
  · have hi' : i.val < 64 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨byte, hbyte⟩
    step with reduce_inner_spec acc byte 0#i32 ha (by simp) (by simp) as ⟨acc1, hacc1⟩
    step as ⟨i2, hi2⟩
    have hacc1L : limbsVal acc1.val < JamCrypto.Ed25519.L := by rw [hacc1]; exact Nat.mod_lt _ hLp
    step with reduce_outer_spec h acc1 i2 hacc1L (by scalar_tac) as ⟨r, hr⟩
    rw [hr, hacc1]
    have hb : byte.val % 2 ^ 8 = byte.val := Nat.mod_eq_of_lt (by scalar_tac)
    simp only [show (0#i32 : I32).val.toNat = 0 from rfl, Nat.sub_zero, hb]
    have hk : 64 - i.val = (63 - i.val) + 1 := by omega
    have hk2 : 64 - i2.val = 63 - i.val := by scalar_tac
    have hlen : (h.val.take (63 - i.val)).length = 63 - i.val := by simp; omega
    rw [hk2, hk, take_succ_getElem _ _ (by simp; omega), leU8_append, hlen]
    have hbv : byte.val = (h.val[63 - i.val]'(by simp; omega)).val := by
      rw [hbyte]; simp [hi1]
    simp only [leU8, Nat.mul_zero, Nat.add_zero, ← hbv]
    apply mod_eq_of_zmod
    push_cast [ZMod.natCast_mod]
    ring
  · have : 64 - i.val = 0 := by scalar_tac
    simp only [WP.spec_ok, this, pow_zero, Nat.mul_one, List.take_zero, leU8, Nat.add_zero]
    exact (Nat.mod_eq_of_lt ha).symm
termination_by 64 - i.val
decreasing_by scalar_decr_tac

/-- The 64-octet digest modulo $L$ (jam-lean `leToNat h % L`). -/
@[step] theorem reduce_digest_spec (h : Std.Array U8 64#usize) :
    scalar.reduce_digest h ⦃ k => limbsVal k.val = leU8 h.val % JamCrypto.Ed25519.L ⦄ := by
  unfold scalar.reduce_digest
  step with reduce_outer_spec h (Std.Array.repeat 4#usize 0#u64) 0#usize
    (by rw [limbsVal_repeat_zero]; exact L_pos) (by simp) as ⟨r, hr⟩
  rw [hr, limbsVal_repeat_zero]
  simp [List.take_of_length_le]

end Refines.JamEd25519
