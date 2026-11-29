import Generated.JamPvm.Funs
import Bridge.JamPvm.Exec

/-! # Programs, registers and exit statuses: the shared interface types of `jam-pvm`

`ProgramBuf::as_program` borrows the owned fields; the bridges `programOf`, `regsOf` and `statusOf`
(constructor or field by field) are lossless. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm

/-- `as_program` borrows exactly the buffer's three fields. -/
theorem as_program_spec (b : program.ProgramBuf) :
    program.ProgramBuf.as_program b ⦃ p =>
      p.code.val = b.code.val ∧ p.mask.val = b.mask.val ∧ p.jump_table.val = b.jump_table.val ⦄ := by
  unfold program.ProgramBuf.as_program
  simp [alloc.vec.Vec.deref]

theorem programOf_injective : Function.Injective programOf := Bridge.Pvm.programOf_injective
theorem regsOf_injective : Function.Injective regsOf := Bridge.Pvm.regsOf_injective
theorem statusOf_injective : Function.Injective statusOf := Bridge.Pvm.statusOf_injective

end Refines.JamPvm
