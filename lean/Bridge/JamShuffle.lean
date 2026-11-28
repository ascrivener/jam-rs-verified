import Aeneas

/-! # Octet strings: Aeneas `u8` lists ↔ jam-lean `ByteArray`

jam-lean's shuffle hashes `ByteArray`s; the Rust works on `&[u8]`, `Vec<u8>` and `[u8; 32]`, which
Aeneas models through `List U8`. `byteArr` reads such a list as a `ByteArray`, octet by octet. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- The octets of an Aeneas `u8` list, as a `ByteArray`. -/
def byteArr (v : List U8) : ByteArray := ⟨(v.map (fun b => UInt8.ofNat b.val)).toArray⟩

/-- `ByteArray.toList` (a loop) is the list of the underlying array. -/
theorem ByteArray.toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  suffices h : ∀ i r, ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i by
    simp [ByteArray.toList, h]
  intro i r
  induction i, r using ByteArray.toList.loop.induct b with
  | case1 i r hi ih =>
    rw [ByteArray.toList.loop]
    simp only [hi, ↓reduceIte]
    rw [ih]
    have hi' : i < b.data.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hi']
    simp [ByteArray.get!, hi]
  | case2 i r hi =>
    rw [ByteArray.toList.loop]
    simp only [hi, ↓reduceIte]
    have : b.data.toList.length ≤ i := by simp; omega
    simp [List.drop_eq_nil_of_le this]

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
  rw [ByteArray.toList_eq_data_toList, ByteArray.data_extract]
  simp [byteArr]
  apply List.ext_getElem (by simp; omega)
  intro n h1 h2
  have : n < 4 := by simpa using h2
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  all_goals simp

end Bridge
