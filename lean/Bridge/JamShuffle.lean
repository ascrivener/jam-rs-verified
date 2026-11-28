import Aeneas
import Spec.ByteArray

/-! # Octet strings: Aeneas `u8` lists ↔ jam-lean `ByteArray`

jam-lean's shuffle hashes `ByteArray`s; the Rust works on `&[u8]`, `Vec<u8>` and `[u8; 32]`, which
Aeneas models through `List U8`. `byteArr` reads such a list as a `ByteArray`, octet by octet. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- The octets of an Aeneas `u8` list, as a `ByteArray`. -/
def byteArr (v : List U8) : ByteArray := ⟨(v.map (fun b => UInt8.ofNat b.val)).toArray⟩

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
