import Refines.JamAccumulate.Invoke

/-! # The `Invoke` contract under a handler invariant

`InvokeRefinesInv inv R` is `InvokeRefines inv R` (#125) for handlers that refine their jam-lean
handler only on states satisfying an invariant `Inv` at the call's gas and keep it
(`HostRefinesWithInv`), from a state satisfying `Inv` at the initial gas and below; the final
handler state satisfies `Inv` at the remaining gas (initial gas less gas used) and below. Accumulation's handler needs it: its
host functions are jam-lean's only on sorted contexts with bounded balances.

It implies `InvokeRefines` (`invokeRefines_of_inv`, at `Inv := True`). Both instances meet it: the
interpreter (`invokeRefinesInv_interp`, here) and the recompiler
(`Refines.JamRecompRt.invokeRefinesInv_recomp`, `Recomp.Arm64.invokeRefinesInv_recomp_arm64`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate jam_pvm Bridge.Pvm Refines.JamPvm

/-- The contract of an `Invoke` instance over memory `M` with representation relation `R`, for
    handlers refining under an invariant. -/
def InvokeRefinesInv {I M : Type} (inv : invoke.Invoke I M) (R : M → PVM.Memory → Prop) : Prop :=
  ∀ {H : Type} (inst : psi_h.Host H M) (f : PVM.HostFn H) (Inv : H → Nat → Prop),
    f.GasNonIncreasing → HostRefinesWithInv inst R Inv f →
    ∀ (self : I) (b a : Slice U8) (i : Usize) (gas : U64) (x : H), InvBelow Inv x gas.val →
      inv.invoke inst self b i gas a x ⦃ r =>
        r.1.1.val = (psiMOf f b i gas a x).1 ∧ invOutputOf r.1.2 = (psiMOf f b i gas a x).2.1 ∧
        r.2.2 = (psiMOf f b i gas a x).2.2 ∧ InvBelow Inv r.2.2 (gas.val - r.1.1.val) ⦄

/-- `InvokeRefinesInv` implies `InvokeRefines` (the invariant `True`). -/
theorem invokeRefines_of_inv {I M : Type} {inv : invoke.Invoke I M} {R : M → PVM.Memory → Prop}
    (h : InvokeRefinesInv inv R) : InvokeRefines inv R := by
  intro H inst f hf hR self b a i gas x
  exact WP.spec_mono (h inst f (fun _ _ => True) hf (hostRefinesWithInv_true hR) self b a i gas x
    (fun _ _ => trivial))
    fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩

/-- The interpreter meets the invariant contract on the page memory, through `memRel`. -/
theorem invokeRefinesInv_interp (h64 : 2 ^ 32 < Usize.max) :
    InvokeRefinesInv invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory memRel := by
  intro H inst f Inv hf hR self b a i gas x hx
  simp only [invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory.invoke]
  step with Refines.JamPvm.psi_m_spec_inv inst f hf Inv (hostRefinesInv_of_withInv hR) b a i gas x hx
    h64 as ⟨p, x1, h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

end Refines.JamAccumulate
