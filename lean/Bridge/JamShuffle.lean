import Aeneas
import Spec.ByteArray
import Bridge.Hash

/-! # Octet strings: Aeneas `u8` lists ↔ jam-lean `ByteArray`

jam-lean's shuffle hashes `ByteArray`s; the Rust works on `&[u8]`, `Vec<u8>` and `[u8; 32]`, which
Aeneas models through `List U8`; `Bridge.byteArr` (`Bridge/Hash.lean`) reads such a list as a
`ByteArray`, octet by octet. These are the lemmas about it the shuffle proofs need. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- An entropy sequence (a Rust `&[u32]`) as jam-lean's `List Nat`. -/
abbrev nats (r : Slice U32) : List Nat := r.val.map (·.val)

/-- `nats` is injective: a `u32` is determined by its value, and a slice by its list. -/
theorem nats_injective : Function.Injective nats := by
  intro a b h
  have hl : a.val = b.val :=
    List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) h
  exact Slice.ext a b hl

/-- Appending octet strings. -/
theorem byteArr_append (a b : List U8) :
    byteArr (a ++ b) = byteArr a ++ byteArr b := by
  apply ByteArray.ext
  simp [byteArr, ByteArray.data_append]

/-- Four octets at offset `o` of a list, read through `ByteArray.extract`. -/
theorem byteArr_extract_four (v : List U8) (o : Nat) (h : o + 4 ≤ v.length) :
    ((byteArr v).extract o (o + 4)).toList =
      [UInt8.ofNat v[o].val, UInt8.ofNat v[o + 1].val, UInt8.ofNat v[o + 2].val,
        UInt8.ofNat v[o + 3].val] := by
  rw [Spec.toList_eq_data, ByteArray.data_extract]
  simp [byteArr]
  apply List.ext_getElem (by simp; omega)
  intro n h1 h2
  have : n < 4 := by simpa using h2
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  all_goals simp

end Bridge
