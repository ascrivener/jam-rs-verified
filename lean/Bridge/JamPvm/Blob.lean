import Bridge.JamPvm.Program
import PVM.Invocation

/-! # Owned programs: the Rust `ProgramBuf` ↔ jam-lean's `PVM.Program`

`programBufOf` reads a `ProgramBuf` field by field: the octets as a `ByteArray`, the bitmask as an
`Array Bool`, the jump-table entries as naturals. It is `programOf` of the borrowed program
(`programBufOf_eq`), and injective. -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

open jam_pvm

/-- An owned program as jam-lean's $(\mathbf{c}, \mathbf{k}, \mathbf{j})$. -/
def programBufOf (b : program.ProgramBuf) : PVM.Program where
  code := byteArray (alloc.vec.Vec.deref b.code)
  mask := b.mask.val.toArray
  jumpTable := (b.jump_table.val.map (fun x => x.val)).toArray

theorem programBufOf_injective : Function.Injective programBufOf := by
  intro a b h
  have hc : byteArray (alloc.vec.Vec.deref a.code) = byteArray (alloc.vec.Vec.deref b.code) :=
    congrArg PVM.Program.code h
  have hm : a.mask.val.toArray = b.mask.val.toArray := congrArg PVM.Program.mask h
  have hj : (a.jump_table.val.map (fun x => x.val)).toArray = (b.jump_table.val.map (fun x => x.val)).toArray :=
    congrArg PVM.Program.jumpTable h
  have hc' := byteArray_injective hc
  have hmv : a.mask.val = b.mask.val := by simpa using hm
  have hjv : a.jump_table.val = b.jump_table.val := by
    have := congrArg Array.toList hj
    simp only [List.toList_toArray] at this
    exact List.map_injective_iff.mpr (fun x y hxy => UScalar.eq_of_val_eq hxy) this
  have hcv : a.code.val = b.code.val := by
    have := congrArg Slice.val hc'; simpa [alloc.vec.Vec.deref] using this
  cases a; cases b
  simp only [program.ProgramBuf.mk.injEq]
  exact ⟨alloc.vec.Vec.ext _ _ hcv, alloc.vec.Vec.ext _ _ hmv, alloc.vec.Vec.ext _ _ hjv⟩

/-- A standard JAM blob's parts as jam-lean's `JamBlob`, field by field. -/
def jamBlobOf (jb : blob.JamBlob) : PVM.JamBlob where
  ro := byteArray (alloc.vec.Vec.deref jb.ro)
  rw := byteArray (alloc.vec.Vec.deref jb.rw)
  heapPages := jb.heap_pages.val
  stackSize := jb.stack_size.val
  code := byteArray (alloc.vec.Vec.deref jb.code)

theorem jamBlobOf_injective : Function.Injective jamBlobOf := by
  intro a b h
  have vec_eq : ∀ x y : alloc.vec.Vec U8,
      byteArray (alloc.vec.Vec.deref x) = byteArray (alloc.vec.Vec.deref y) → x = y := by
    intro x y hxy
    have := congrArg Slice.val (byteArray_injective hxy)
    exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref] using this)
  have h1 := vec_eq _ _ (congrArg PVM.JamBlob.ro h)
  have h2 := vec_eq _ _ (congrArg PVM.JamBlob.rw h)
  have h3 : a.heap_pages = b.heap_pages := UScalar.eq_of_val_eq (congrArg PVM.JamBlob.heapPages h)
  have h4 : a.stack_size = b.stack_size := UScalar.eq_of_val_eq (congrArg PVM.JamBlob.stackSize h)
  have h5 := vec_eq _ _ (congrArg PVM.JamBlob.code h)
  cases a; cases b
  simp only [blob.JamBlob.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5⟩

end Bridge.Pvm
