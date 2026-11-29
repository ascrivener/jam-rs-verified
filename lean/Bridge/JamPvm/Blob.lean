import Bridge.JamPvm.Program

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

end Bridge.Pvm
