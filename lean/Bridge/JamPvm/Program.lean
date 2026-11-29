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

/-! ## Results decided by evaluation -/

/-- `r` returns `ok x` with `p x`. A Boolean, so `decide` can check it over all inputs. -/
def okIs {α} (r : Result α) (p : α → Bool) : Bool :=
  match r.match with
  | .ok x => p x
  | _ => false

theorem okIs_spec {α} {r : Result α} {p : α → Bool} (h : okIs r p = true) : r ⦃ x => p x = true ⦄ := by
  unfold okIs at h
  split at h
  · rename_i x hx; rw [Result.match.isOk] at hx; subst hx; simpa using h
  · simp at h

theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]

theorem u8_ofNat_val (b : U8) : (⟨BitVec.ofNat 8 b.val⟩ : U8) = b := by
  cases b; simp [UScalar.val]

/-- Reading octets is lossless. -/
theorem byteArray_injective : Function.Injective byteArray := by
  intro s t h
  have hf : Function.Injective (fun b : U8 => UInt8.ofNat b.val) := by
    intro x y hxy
    have hx : x.val < 256 := by have := x.hBounds; simpa [U8.size, U8.numBits] using this
    have hy : y.val < 256 := by have := y.hBounds; simpa [U8.size, U8.numBits] using this
    have := congrArg UInt8.toNat hxy
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    scalar_tac
  have hl : s.val.map (fun b : U8 => UInt8.ofNat b.val) = t.val.map (fun b : U8 => UInt8.ofNat b.val) := by
    have := congrArg (fun b : ByteArray => b.data.toList) h
    simpa [byteArray] using this
  exact (Slice.eq_iff s t).mpr (List.map_injective_iff.mpr hf hl)

end Bridge.Pvm
