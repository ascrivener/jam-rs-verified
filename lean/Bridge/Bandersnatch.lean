import Bridge.Bytes
import Spec.Sha512
import Generated.JamBandersnatch.Types

/-! # Bandersnatch crate bridges and the SHA-512 parameter

* `abytes`: the octets of a fixed-size Aeneas `[u8; n]` array as jam-lean's `List UInt8` (octet by
  octet, as `Bridge.sbytes` does for slices); injective (`abytes_injective`).
* `Sha512Refines f`: the one hypothesis on the Rust `Sha512` trait instance: on every input it
  returns, without panicking, the 64 octets of jam-lean's `JAM.Sha512.hash`. `sha512Refines_model`
  shows it is satisfiable: `sha512Model` computes jam-lean's own hash. -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- The octets of an Aeneas `[u8; n]` array, as jam-lean's `List UInt8`. -/
def abytes {n : Usize} (a : Std.Array U8 n) : List UInt8 := a.val.map (fun b => UInt8.ofNat b.val)

theorem abytes_injective (n : Usize) : Function.Injective (abytes (n := n)) := by
  intro a b h
  apply Std.Array.ext
  exact (map_ofNat_inj _ _).mp h

/-- The hypothesis on a Rust SHA-512 instance: it returns jam-lean's `JAM.Sha512.hash` of every
    input, without panicking. -/
def Sha512Refines (f : Slice U8 → Result (Std.Array U8 64#usize)) : Prop :=
  ∀ m : Slice U8, ∃ b, f m = ok b ∧ abytes b = JAM.Sha512.hash (sbytes m)

/-- The octets of a `List UInt8` as Aeneas `u8`s. -/
def toU8s (l : List UInt8) : List U8 := l.map fun x => (⟨BitVec.ofNat 8 x.toNat⟩ : U8)

theorem map_toU8s (l : List UInt8) : (toU8s l).map (fun b => UInt8.ofNat b.val) = l := by
  simp only [toU8s, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x _
  show UInt8.ofNat (BitVec.ofNat 8 x.toNat).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt, UInt8.ofNat_toNat]

/-- A model SHA-512 instance: jam-lean's own hash. -/
def sha512Model (m : Slice U8) : Result (Std.Array U8 64#usize) :=
  ok (Std.Array.make 64#usize (toU8s (JAM.Sha512.hash (sbytes m)))
    (by simp [toU8s, Spec.Sha512.hash_length]))

/-- `Sha512Refines` is satisfiable. -/
theorem sha512Refines_model : Sha512Refines sha512Model := fun m =>
  ⟨_, rfl, by simp [abytes, Std.Array.make, map_toU8s]⟩

/-- The model as a Rust trait instance. -/
def sha512Inst : jam_bandersnatch.Sha512 Unit := ⟨sha512Model⟩

end Bridge
