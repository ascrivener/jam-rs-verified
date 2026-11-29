import Generated.JamPvm.Funs
import Bridge.JamPvm.Program
import PVM.Invocation

/-! # The output of $\Psi_M$: `psi_m::InvOutput` as jam-lean's `PVM.InvOutput`, constructor by constructor -/

open Aeneas Aeneas.Std Result

namespace Bridge.Pvm

open jam_pvm

/-- A Rust $\Psi_M$ output as jam-lean's: the octets of `Ok` as a `ByteArray`. -/
def invOutputOf : psi_m.InvOutput → PVM.InvOutput
  | .Ok v => .ok (byteArray (alloc.vec.Vec.deref v))
  | .Panic => .panic
  | .Oog => .oog

theorem invOutputOf_injective : Function.Injective invOutputOf := by
  intro a b h
  cases a <;> cases b <;> simp only [invOutputOf, reduceCtorEq, PVM.InvOutput.ok.injEq] at h ⊢
  rename_i v w
  have := congrArg Slice.val (byteArray_injective h)
  rw [alloc.vec.Vec.ext v w (by simpa [alloc.vec.Vec.deref] using this)]

end Bridge.Pvm
