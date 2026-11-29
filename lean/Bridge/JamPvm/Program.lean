import Aeneas
import PVM.Blob
import Generated.JamPvm.Types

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

/-! ## Programs and registers -/

theorem u64_ofNat_injective (x y : U64) (h : UInt64.ofNat x.val = UInt64.ofNat y.val) : x = y := by
  have hx : x.val < 2 ^ 64 := by have := x.hBounds; simpa [U64.size, U64.numBits] using this
  have hy : y.val < 2 ^ 64 := by have := y.hBounds; simpa [U64.size, U64.numBits] using this
  have := congrArg UInt64.toNat h
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  scalar_tac


open jam_pvm

/-- A Rust program as jam-lean's `PVM.Program`, field by field. -/
def programOf (p : program.Program) : PVM.Program :=
  { code := byteArray p.code, mask := p.mask.val.toArray,
    jumpTable := (p.jump_table.val.map (fun x => x.val)).toArray }

@[simp] theorem programOf_code (p : program.Program) : (programOf p).code = byteArray p.code := rfl
@[simp] theorem programOf_mask (p : program.Program) : (programOf p).mask = p.mask.val.toArray := rfl

theorem programOf_injective : Function.Injective programOf := by
  intro p q h
  have hc : byteArray p.code = byteArray q.code := congrArg PVM.Program.code h
  have hm : p.mask.val.toArray = q.mask.val.toArray := congrArg PVM.Program.mask h
  have hj := congrArg (fun P => P.jumpTable.toList) h
  simp only [programOf, List.toList_toArray] at hj
  have hj' : p.jump_table.val = q.jump_table.val :=
    List.map_injective_iff.mpr (fun x y hxy => by scalar_tac) hj
  cases p; cases q
  simp only [program.Program.mk.injEq]
  exact ⟨byteArray_injective hc, (Slice.eq_iff _ _).mpr (by simpa using hm), (Slice.eq_iff _ _).mpr hj'⟩

/-- The Rust register file as jam-lean's `PVM.Regs`, register by register. -/
def regsOf (r : Std.Array U64 13#usize) : PVM.Regs :=
  ⟨(r.val.map (fun x => UInt64.ofNat x.val)).toArray, by simp⟩

theorem regsOf_injective : Function.Injective regsOf := by
  intro r s h
  have := congrArg (fun v : PVM.Regs => v.toArray.toList) h
  simp only [regsOf, Vector.toArray_mk, List.toList_toArray] at this
  have hf : Function.Injective (fun x : U64 => UInt64.ofNat x.val) :=
    fun x y hxy => u64_ofNat_injective x y hxy
  exact Std.Array.ext r s (List.map_injective_iff.mpr hf this)

end Bridge.Pvm
