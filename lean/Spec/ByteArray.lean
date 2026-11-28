/-! # `ByteArray` facts from Lean core (not about jam-lean)

jam-lean's octet strings are `ByteArray`s; these lemmas read a `ByteArray` built from a list as
that list. -/

namespace Spec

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

@[simp] theorem toList_ofList (l : List UInt8) : (ByteArray.mk l.toArray).toList = l := by
  simp [toList_eq_data]

@[simp] theorem size_ofList (l : List UInt8) : (ByteArray.mk l.toArray).size = l.length := by
  simp [ByteArray.size]

@[simp] theorem getElem?_ofList (l : List UInt8) (i : Nat) : (ByteArray.mk l.toArray)[i]? = l[i]? := by
  by_cases h : i < l.length
  · rw [getElem?_pos (ByteArray.mk l.toArray) i (by simpa [ByteArray.size] using h),
      List.getElem?_eq_getElem h]
    simp [ByteArray.getElem_eq_getElem_data]
  · rw [getElem?_neg (ByteArray.mk l.toArray) i (by simpa [ByteArray.size] using h),
      List.getElem?_eq_none (by omega)]

theorem extract_toList_ofList (l : List UInt8) (a b : Nat) :
    ((ByteArray.mk l.toArray).extract a b).toList = (l.drop a).take (b - a) := by
  rw [toList_eq_data, ByteArray.data_extract]
  simp [List.extract]

end Spec
