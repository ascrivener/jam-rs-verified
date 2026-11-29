import Generated.JamPvm.Funs
import Bridge.JamPvm.Program
import Bridge.JamPvm.Memory
import PVM.Invocation

/-! # Host-call handlers: the exit-reason bridge and the refinement hypothesis

`hostStatusOf` maps the Rust `psi_h::HostStatus` to jam-lean's `PVM.HostStatus`, constructor by
constructor. `HostRefines inst f` is the hypothesis of the $\Psi_H$ theorems on a Rust handler: its
`call` returns `ok` and equals the jam-lean handler `f` under the bridges, keeping `MemInv`. The
handler's context is the Rust handler itself (jam-lean's `X := H`), so it needs no bridge. -/

open Aeneas Aeneas.Std Result

namespace Bridge.Pvm

open jam_pvm

/-- A Rust host-call exit reason as jam-lean's. -/
def hostStatusOf : psi_h.HostStatus → PVM.HostStatus
  | .Cont => .cont
  | .Panic => .panic
  | .Oog => .oog

theorem hostStatusOf_injective : Function.Injective hostStatusOf := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- The Rust handler `inst` refines jam-lean's handler `f`: for every call `h`, gas, registers,
    memory satisfying `MemInv` and context `x`, `inst.call x h g regs mem` returns `ok`, its exit
    reason, gas, registers, memory and context are `f`'s, and the memory still satisfies `MemInv`. -/
def HostRefines {H : Type} (inst : psi_h.Host H) (f : PVM.HostFn H) : Prop :=
  ∀ (x : H) (h g : U64) (regs : Std.Array U64 13#usize) (mem : memory.Memory), MemInv mem →
    inst.call x h g regs mem ⦃ r =>
      hostStatusOf r.1.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).status ∧
      r.1.2.val = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).gas.toNat ∧
      r.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).ctx ∧
      regsOf r.2.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).regs ∧
      memoryOf r.2.2.2 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).mem ∧
      MemInv r.2.2.2 ⦄

end Bridge.Pvm
