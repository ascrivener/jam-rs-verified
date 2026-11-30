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

/-! ## Handlers that refine under an invariant on their state

A handler may refine jam-lean's only on states satisfying an invariant `Inv` (accumulation's
handler, on sorted contexts with a bounded balance). The invariant may depend on the gas at the host
call (`Inv x g`): accumulation bounds the vectors a call may grow by the gas it would cost to grow
them. These variants restrict `HostRefines` and `HostRefinesWith` to states satisfying `Inv` at the
call's gas, and add that the result satisfies `Inv` at its remaining gas and every lower level
(`InvBelow`): Ψ only lowers the gas between host calls, so the next call finds `Inv`. At
`Inv := fun _ _ => True` they are the originals (`hostRefinesInv_true`, `hostRefinesWithInv_true`). -/

/-- `Inv` of `x` at gas `g` and every lower gas. -/
def InvBelow {H : Type} (Inv : H → Nat → Prop) (x : H) (g : Nat) : Prop := ∀ g' ≤ g, Inv x g'

theorem InvBelow.mono {H : Type} {Inv : H → Nat → Prop} {x : H} {g g' : Nat} (h : InvBelow Inv x g)
    (hg : g' ≤ g) : InvBelow Inv x g' := fun g'' hg'' => h g'' (Nat.le_trans hg'' hg)

/-- `HostRefines` on handler states satisfying `Inv` at the call's gas; the result satisfies `Inv`
    at its remaining gas and below. -/
def HostRefinesInv {H : Type} (inst : psi_h.Host H memory.Memory) (Inv : H → Nat → Prop)
    (f : PVM.HostFn H) : Prop :=
  ∀ (x : H) (h g : U64) (regs : Std.Array U64 13#usize) (mem : memory.Memory), Inv x g.val →
    MemInv mem →
    inst.call x h g regs mem ⦃ r =>
      hostStatusOf r.1.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).status ∧
      r.1.2.val = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).gas.toNat ∧
      r.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).ctx ∧
      regsOf r.2.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).regs ∧
      memoryOf r.2.2.2 = (f h.val (UInt64.ofNat g.val) (regsOf regs) (memoryOf mem) x).mem ∧
      MemInv r.2.2.2 ∧ InvBelow Inv r.2.1 r.1.2.val ⦄

/-- `HostRefinesWith` on handler states satisfying `Inv` at the call's gas; the result satisfies
    `Inv` at its remaining gas and below. -/
def HostRefinesWithInv {H M : Type} (inst : psi_h.Host H M) (R : M → PVM.Memory → Prop)
    (Inv : H → Nat → Prop) (f : PVM.HostFn H) : Prop :=
  ∀ (x : H) (h g : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory), Inv x g.val →
    R m μ →
    inst.call x h g regs m ⦃ r =>
      hostStatusOf r.1.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).status ∧
      r.1.2.val = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).gas.toNat ∧
      r.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).ctx ∧
      regsOf r.2.2.1 = (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).regs ∧
      R r.2.2.2 (f h.val (UInt64.ofNat g.val) (regsOf regs) μ x).mem ∧
      InvBelow Inv r.2.1 r.1.2.val ⦄

theorem hostRefinesInv_true {H : Type} {inst : psi_h.Host H memory.Memory} {f : PVM.HostFn H}
    (hh : HostRefines inst f) : HostRefinesInv inst (fun _ _ => True) f :=
  fun x h g regs mem _ hinv => WP.spec_mono (hh x h g regs mem hinv) fun _ hr => ⟨hr.1, hr.2.1,
    hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, fun _ _ => trivial⟩

theorem hostRefinesWithInv_true {H M : Type} {inst : psi_h.Host H M} {R : M → PVM.Memory → Prop}
    {f : PVM.HostFn H} (hh : HostRefinesWith inst R f) :
    HostRefinesWithInv inst R (fun _ _ => True) f :=
  fun x h g regs m μ _ hR => WP.spec_mono (hh x h g regs m μ hR) fun _ hr => ⟨hr.1, hr.2.1,
    hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, fun _ _ => trivial⟩

/-- `HostRefinesInv` is the page-memory instance of `HostRefinesWithInv`. -/
theorem hostRefinesInv_of_withInv {H : Type} {inst : psi_h.Host H memory.Memory}
    {Inv : H → Nat → Prop} {f : PVM.HostFn H} (hh : HostRefinesWithInv inst memRel Inv f) :
    HostRefinesInv inst Inv f :=
  fun x h g regs mem hx hinv => WP.spec_mono (hh x h g regs mem _ hx ⟨hinv, rfl⟩)
    fun _ ⟨h1, h2, h3, h4, ⟨h6, h5⟩, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩

end Bridge.Pvm
