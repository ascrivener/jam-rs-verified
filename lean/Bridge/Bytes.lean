import Aeneas
import Spec.ByteArray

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

@[simp] theorem blob_toList (s : Slice Std.U8) : (blob s).toList = sbytes s := by
  simp [blob, Spec.toList_eq_data]

@[simp] theorem blob_size (s : Slice Std.U8) : (blob s).size = s.val.length := by
  simp [blob, ByteArray.size]

/-- Reading `u8`s as `UInt8`s is injective. -/
theorem map_ofNat_inj (u v : List Std.U8) :
    u.map (fun b => UInt8.ofNat b.val) = v.map (fun b => UInt8.ofNat b.val) ↔ u = v := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr _ h
    intro a b hab
    have h1 : (UInt8.ofNat a.val).toNat = a.val := by simp
    have h2 : (UInt8.ofNat b.val).toNat = b.val := by simp
    have := congrArg UInt8.toNat hab
    simp only [] at this
    scalar_tac
  · rintro rfl; rfl

/-- A run of octets equals `bs[pos .. pos + |e|)` iff they agree pointwise. -/
theorem map_eq_take_drop_iff (e bs : List Std.U8) (pos : Nat) :
    e.map (fun b => UInt8.ofNat b.val) =
        ((bs.map (fun b => UInt8.ofNat b.val)).drop pos).take e.length ↔
      ∀ j, j < e.length → e[j]? = bs[pos + j]? := by
  rw [← List.map_drop, ← List.map_take, map_ofNat_inj]
  constructor
  · intro heq j hj
    rw [heq, List.getElem?_take, ite_eq_left hj, List.getElem?_drop]
  · intro hall
    apply List.ext_getElem?
    intro j
    by_cases hj : j < e.length
    · rw [hall j hj, List.getElem?_take, ite_eq_left hj, List.getElem?_drop]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_take, ite_eq_right hj]

/-- `bytes` is injective: it loses nothing. -/
theorem bytes_injective : Function.Injective bytes := by
  intro v w h
  exact alloc.vec.Vec.ext _ _ ((map_ofNat_inj _ _).mp h)

/-- `sbytes` is injective. -/
theorem sbytes_injective : Function.Injective sbytes := by
  intro v w h
  exact Slice.ext _ _ ((map_ofNat_inj _ _).mp h)

/-- `blob` is injective. -/
theorem blob_injective : Function.Injective blob := by
  intro v w h
  apply sbytes_injective
  have := congrArg ByteArray.toList h
  simpa using this

/-- `Vec::extend_from_slice` on octets appends the slice (`u8`'s `Clone` is the identity). -/
@[step]
theorem extend_from_slice_u8_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [alloc.vec.Vec.length, Slice.length, h, _root_.dite_true]
  step*

end Bridge
