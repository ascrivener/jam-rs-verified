import Aeneas
import PVM.Blob

/-! # PVM program data: Aeneas slices ↔ jam-lean's `PVM.Program`

The Rust takes the instruction data $\mathbf{c}$ as a `&[u8]` and the opcode bitmask $\mathbf{k}$ as a
`&[bool]`, which Aeneas models as `Slice U8` and `Slice Bool`. jam-lean's `Program` holds them as a
`ByteArray` and an `Array Bool`. The refinement theorems assume `P.code = Bridge.Pvm.byteArray code`
and `P.mask = mask.val.toArray`. -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

/-- The octets of an Aeneas `u8` slice, as a `ByteArray`. -/
def byteArray (s : Slice U8) : ByteArray := ⟨(s.val.map (fun b => UInt8.ofNat b.val)).toArray⟩

@[simp] theorem byteArray_size (s : Slice U8) : (byteArray s).size = s.length := by
  simp [byteArray, ByteArray.size, Slice.length]

theorem byteArray_getElem_toNat (s : Slice U8) (j : Nat) (h : j < (byteArray s).size) :
    (byteArray s)[j].toNat = (s.val[j]'(by simpa [Slice.length] using h)).val := by
  simp only [byteArray, ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_map]
  exact Nat.mod_eq_of_lt (by have := (s.val[j]'(by simpa [Slice.length] using h)).hBounds; scalar_tac)

end Bridge.Pvm
