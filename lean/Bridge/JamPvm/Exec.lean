import Bridge.JamPvm.Program
import PVM.Exec

/-! # Execution status: `jam_pvm.exec.Status` ↔ jam-lean's `PVM.Status` -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

open jam_pvm

/-- A Rust exit status as jam-lean's, constructor by constructor. -/
def statusOf : exec.Status → PVM.Status
  | .Cont => .cont
  | .Halt => .halt
  | .Panic => .panic
  | .Oog => .oog
  | .Fault a => .fault (UInt64.ofNat a.val)
  | .Host h => .host (UInt64.ofNat h.val)

theorem statusOf_injective : Function.Injective statusOf := by
  intro a b h
  cases a <;> cases b <;> simp only [statusOf, reduceCtorEq, PVM.Status.fault.injEq,
    PVM.Status.host.injEq] at h ⊢
  all_goals rw [u64_ofNat_injective _ _ h]

end Bridge.Pvm
