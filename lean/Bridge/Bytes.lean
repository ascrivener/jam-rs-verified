import Aeneas

/-! # Octet strings: Aeneas `Vec U8` ↔ jam-lean `List UInt8`

jam-lean's codec produces `List UInt8`; the Rust writes into a `Vec<u8>`, which Aeneas models as
`alloc.vec.Vec Std.U8` (a `List U8` whose length fits a `usize`). `bytes` reads the latter as the
former, octet by octet. -/

open Aeneas Aeneas.Std

namespace Bridge

/-- The octets of an Aeneas `u8` vector, as jam-lean's `List UInt8`. -/
def bytes (v : alloc.vec.Vec Std.U8) : List UInt8 := v.val.map (fun b => UInt8.ofNat b.val)

@[simp] theorem bytes_def (v : alloc.vec.Vec Std.U8) :
    bytes v = v.val.map (fun b => UInt8.ofNat b.val) := rfl

/-- The octets of an Aeneas `u8` slice, as jam-lean's `List UInt8`. -/
def sbytes (s : Slice Std.U8) : List UInt8 := s.val.map (fun b => UInt8.ofNat b.val)

@[simp] theorem sbytes_def (s : Slice Std.U8) :
    sbytes s = s.val.map (fun b => UInt8.ofNat b.val) := rfl

/-- The `ByteArray` holding the octets of a slice: how a Rust `&[u8]` is read as jam-lean's $\mathbb{B}$. -/
def blob (s : Slice Std.U8) : ByteArray := ⟨(sbytes s).toArray⟩

/-- `ByteArray.toList` lists the underlying array. -/
theorem toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices h : ∀ i r, ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i by
    simpa [ByteArray.toList] using h 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r h ih =>
    rw [ByteArray.toList.loop, ite_eq_left h, ih]
    have hi : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    rw [List.reverse_cons, List.append_assoc, List.drop_eq_getElem_cons hi, List.singleton_append]
    have hb : bs.get! i = bs.data.toList[i] := by
      show bs.data[i]! = bs.data.toList[i]
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
    rw [hb]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h]
    have : bs.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le this]

@[simp] theorem blob_toList (s : Slice Std.U8) : (blob s).toList = sbytes s := by
  simp [blob, toList_eq_data]

@[simp] theorem blob_size (s : Slice Std.U8) : (blob s).size = s.val.length := by
  simp [blob, ByteArray.size]

/-- `Vec::extend_from_slice` on octets appends the slice (`u8`'s `Clone` is the identity). -/
@[step]
theorem extend_from_slice_u8_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [alloc.vec.Vec.length, Slice.length, h, _root_.dite_true]
  step*

end Bridge
