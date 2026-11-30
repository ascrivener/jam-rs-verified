import Generated.JamAccumulate.Funs
import Refines.JamPvm.PsiM

/-! # $\Psi_M$ as a parameter: the `Invoke` contract and the interpreter's witness

`crates/jam-accumulate/src/invoke.rs`. Accumulation calls service code through any instance of the
Rust trait `Invoke<M>`. `InvokeRefines inv R` is the contract such an instance must meet: for every
handler that refines a jam-lean host function `f` (over the instance's memory, through its
representation relation `R`) and never increases gas, `invoke` returns jam-lean's $\Psi_M$ with `f`:
the gas left, the output and the handler's context. It is `Refines.JamPvm.psi_m_spec`'s
postcondition, with `HostRefines` generalised to `HostRefinesWith` so that an instance over another
memory (the recompiler's native region) can meet it.

The interpreter meets it (`invokeRefines_interp`, from `psi_m_spec`). Theorems about accumulation
take `InvokeRefines inv R` as a hypothesis, and this witness shows it is satisfiable. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate jam_pvm Bridge.Pvm Refines.JamPvm

/-- The contract of an `Invoke` instance over memory `M` with representation relation `R`. -/
def InvokeRefines {I M : Type} (inv : invoke.Invoke I M) (R : M → PVM.Memory → Prop) : Prop :=
  ∀ {H : Type} (inst : psi_h.Host H M) (f : PVM.HostFn H), f.GasNonIncreasing →
    HostRefinesWith inst R f →
    ∀ (self : I) (b a : Slice U8) (i : Usize) (gas : U64) (x : H),
      inv.invoke inst self b i gas a x ⦃ r =>
        r.1.1.val = (psiMOf f b i gas a x).1 ∧ invOutputOf r.1.2 = (psiMOf f b i gas a x).2.1 ∧
        r.2.2 = (psiMOf f b i gas a x).2.2 ⦄

/-- The interpreter (`Interp`, which calls `jam_pvm::psi_m::psi_m`) meets the contract on the page
    memory, through `memRel`. -/
theorem invokeRefines_interp (h64 : 2 ^ 32 < Usize.max) :
    InvokeRefines invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory memRel := by
  intro H inst f hf hR self b a i gas x
  simp only [invoke.Interp.Insts.Jam_accumulateInvokeInvokeMemory.invoke]
  have hh : HostRefines inst f := (hostRefines_iff_with inst f).mpr hR
  step with Refines.JamPvm.psi_m_spec inst f hf hh b a i gas x h64 as ⟨p, x1, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end Refines.JamAccumulate
