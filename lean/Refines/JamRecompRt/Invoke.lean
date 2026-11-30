import Refines.JamRecompRt.PsiM
import Refines.JamAccumulate.InvokeInv

/-! # The recompiler meets accumulation's `Invoke` contract

`crates/jam-recomp-rt/src/invoke.rs`: `Recomp` is an `Invoke<NativeMem>` instance calling
`psi_m_native`. `invokeRefines_recomp` proves `Refines.JamAccumulate.InvokeRefines` for it through
`nativeRel`, from `psi_m_native_spec`. Theorems about accumulation that take `InvokeRefines inv R`
as a hypothesis thereby apply to the recompiler, under the trusted `NativeRuntime′` and the target
compiler's `CompilerOK` (on ARM64: `Recomp.Arm64.invokeRefines_recomp_arm64`). -/

namespace Refines.JamRecompRt

open Aeneas Aeneas.Std Result WP jam_recomp_rt Bridge.Pvm Refines.JamAccumulate

/-- **`invokeRefines_recomp`** (target-generic): the recompiler `Recomp` over a runtime meeting
    the trusted `NativeRuntime′` (H6), on a target whose compiler meets `CompilerOK`, meets
    accumulation's `Invoke` contract on the native memory through `nativeRel`. -/
theorem invokeRefines_recomp (T : RecompilerCore.Target) {R : Type} (rtI : psi_m.Runtime R)
    (hrt : NativeRuntime' T rtI) (hcomp : CompilerOK T) (h64 : 2 ^ 32 < Usize.max) :
    InvokeRefines (invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI) nativeRel := by
  intro H inst f hf hR self b a i gas x
  simp only [invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem,
    invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem.invoke]
  step with psi_m_native_spec T rtI hrt hcomp inst f hf hR self.rt b a i gas x h64
    as ⟨p, t, host1, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

/-- **`invokeRefinesInv_recomp`** (target-generic): the recompiler meets the invariant `Invoke`
    contract (`InvokeRefinesInv`) on the native memory, under `NativeRuntime′` and `CompilerOK`. -/
theorem invokeRefinesInv_recomp (T : RecompilerCore.Target) {R : Type} (rtI : psi_m.Runtime R)
    (hrt : NativeRuntime' T rtI) (hcomp : CompilerOK T) (h64 : 2 ^ 32 < Usize.max) :
    InvokeRefinesInv (invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI) nativeRel := by
  intro H inst f Inv hf hR self b a i gas x hx
  simp only [invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem,
    invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem.invoke]
  step with psi_m_native_spec_inv T rtI hrt hcomp inst f hf Inv hR self.rt b a i gas x hx h64
    as ⟨p, t, host1, h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

end Refines.JamRecompRt
