import Generated.JamPvm.Funs
import Bridge.JamPvm.Program
import Bridge.JamPvm.Memory
import Bridge.JamPvm.Mem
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
def HostRefines {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H) : Prop :=
  ∀ (x : H) (h g : U64) (regs : Std.Array U64 13#usize) (mem : memory.Memory), MemInv mem →
    inst.call x h g regs mem ⦃ r =>
      hostStatusOf r.1.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).status ∧
      r.1.2.val = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).gas.toNat ∧
      r.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).ctx ∧
      regsOf r.2.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).regs ∧
      memoryOf r.2.2.2 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).mem ∧
      MemInv r.2.2.2 ⦄

/-- The handler hypothesis for any memory instance: `inst.call` refines jam-lean's handler `f`
    through the representation relation `R` (`MemOK`). For a handler written against the `Mem`
    trait it is proved once, for every `R` meeting `MemOK inst.memMemInst R`, and then holds for the
    page memory (`memRel`) and the recompiler's native region alike. -/
def HostRefinesWith {H M : Type} (inst : psi_h.Host H M) (R : M → PVM.Memory → Prop)
    (f : PVM.HostFn H) : Prop :=
  ∀ (x : H) (h g : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory), R m μ →
    inst.call x h g regs m ⦃ r =>
      hostStatusOf r.1.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).status ∧
      r.1.2.val = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).gas.toNat ∧
      r.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).ctx ∧
      regsOf r.2.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).regs ∧
      R r.2.2.2 (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).mem ⦄

/-- `HostRefines` is the page-memory instance of `HostRefinesWith`. -/
theorem hostRefines_iff_with {H : Type} (inst : psi_h.Host H memory.Memory) (f : PVM.HostFn H) :
    HostRefines inst f ↔ HostRefinesWith inst memRel f := by
  constructor
  · rintro hh x h g regs m μ ⟨hinv, rfl⟩
    apply WP.spec_mono (hh x h g regs m hinv)
    rintro r ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h6, h5⟩
  · intro hh x h g regs m hinv
    apply WP.spec_mono (hh x h g regs m _ ⟨hinv, rfl⟩)
    rintro r ⟨h1, h2, h3, h4, h6, h5⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

end Bridge.Pvm
