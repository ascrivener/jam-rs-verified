import RecompArm64.EndToEndFinal
import Refines.JamRecompRt.Invoke

/-!
# The native runtime on ARM64 (piece 4)

- `psi_h_native_arm64`: `psi_h_native_spec` for the ARM64 target, with the module's
  `CallSimulation` discharged by `arm64_compile_correct'`. For every blob, on a 64-bit target:
  compile it, install its code at a code base and return address `place_code` accepts, and run the
  native host loop with a call meeting `NativeCallAt` (trusted, H6) and a handler meeting
  `HostRefinesWith` (H7). The result is jam-lean's Ψ*_H.
- `compilerOK_arm64`: the ARM64 compiler meets `CompilerOK` (`arm64_compile_correct'`,
  `compile_code4`, `compile_size`).
- `psi_m_native_arm64`: `psi_m_native_spec` for ARM64. With a runtime meeting `NativeRuntime′`
  (trusted, H6) and a handler meeting `HostRefinesWith` (H7), `psi_m_native` is jam-lean's Ψ_M.
-/

namespace Recomp.Arm64

open Aeneas Aeneas.Std WP jam_recomp_arm64 jam_recomp_rt Refines.JamRecompArm64 RecompilerCore
open Bridge.Recomp Bridge.RecompRt Bridge.Pvm Refines.JamRecompRt

theorem psi_h_native_arm64 {C H : Type} (callI : host_loop.Call C) (blob : Slice U8)
    (m : jam_recomp_arm64.module.Module) (hm : compile.compile blob = .ok m)
    (cb ex : U64) (pl : place.Placed) (hpl : place.place_code m cb ex = .ok (some pl))
    (P : C → Prop) (hcall : NativeCallAt target (moduleOf m) cb.bv ex.bv callI P)
    (hi : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H) (hf : f.GasNonIncreasing)
    (hhost : HostRefinesWith hi nativeRel f)
    (c : C) (hP : P c) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory)
    (hμ : nativeRel mem μ)
    (i gas : U64) (ch : Bool) (regs : Std.Array U64 13#usize) (x : H) (h64 : 2 ^ 32 < Usize.max) :
    host_loop.psi_h_native callI hi blob pl c ctx mem i gas ch regs x ⦃ r =>
      statusOf r.1.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).status ∧
      r.1.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).pc % 2 ^ 64 ∧
      r.1.2.2.1.val = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).gas.toNat ∧
      r.1.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).charged ∧
      regsOf r.2.2.2.2.1 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).regs ∧
      r.2.2.2.2.2 = (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).ctx ∧
      nativeRel r.2.2.2.1 (PVM.psiHStar (byteArray blob) i.val (UInt64.ofNat gas.val) ch
        (regsOf regs) μ f x).mem ⦄ := by
  have hc := arm64_compile_correct' blob h64
  rw [hm, WP.spec_ok] at hc
  exact psi_h_native_spec target callI m cb ex pl hpl P hcall hi f hf hhost blob
    (fun mb pb xb db hb => hc _ hb) c hP ctx mem μ hμ i gas ch regs x h64

/-- The ARM64 compiler meets `CompilerOK`: every compiled module meets `ModOK` (whole words,
    `compile_code4`; under 2^51 bytes and 2^24 djump entries, `compile_size`) and simulates Ψ at
    every accepted placement (`arm64_compile_correct'`). -/
theorem compilerOK_arm64 (h64 : 2 ^ 32 < Usize.max) : CompilerOK target := by
  intro blob
  obtain ⟨m, hm, hc⟩ := spec_eq_ok (arm64_compile_correct' blob h64)
  have h4 := Lay.compile_code4 blob h64
  have hs := Lay.compile_size blob h64
  rw [hm, WP.spec_ok] at h4 hs ⊢
  exact ⟨⟨h4, by omega, by omega⟩, hc⟩

/-- **`psi_m_native_arm64`**: Ψ_M on the native runtime, ARM64. For a runtime meeting the trusted
    `NativeRuntime′` (H6) and a handler over the native memory refining a jam-lean handler `f`
    (`HostRefinesWith`, H7) that never adds gas, `psi_m_native` returns jam-lean's Ψ_M: gas used,
    output and handler context. Only other hypothesis: `h64`. -/
theorem psi_m_native_arm64 {R H : Type} (rtI : psi_m.Runtime R) (hrt : NativeRuntime' target rtI)
    (inst : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H)
    (hf : f.GasNonIncreasing) (hhost : HostRefinesWith inst nativeRel f) (rt : R)
    (b a : Slice U8) (i : Usize) (gas : U64) (x : H) (h64 : 2 ^ 32 < Usize.max) :
    psi_m.psi_m_native rtI inst rt b i gas a x ⦃ r =>
      r.1.1.val = (Refines.JamPvm.psiMOf f b i gas a x).1 ∧
      invOutputOf r.1.2 = (Refines.JamPvm.psiMOf f b i gas a x).2.1 ∧
      r.2.2 = (Refines.JamPvm.psiMOf f b i gas a x).2.2 ⦄ :=
  psi_m_native_spec target rtI hrt (compilerOK_arm64 h64) inst f hf hhost rt b a i gas x h64

/-- **`invokeRefines_recomp_arm64`**: on ARM64, the recompiler over a runtime meeting the trusted
    `NativeRuntime′` (H6) meets accumulation's `Invoke` contract on the native memory. Only other
    hypothesis: `h64`. -/
theorem invokeRefines_recomp_arm64 {R : Type} (rtI : psi_m.Runtime R)
    (hrt : NativeRuntime' target rtI) (h64 : 2 ^ 32 < Usize.max) :
    Refines.JamAccumulate.InvokeRefines (invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI)
      nativeRel :=
  invokeRefines_recomp target rtI hrt (compilerOK_arm64 h64) h64

/-- **`invokeRefinesInv_recomp_arm64`**: on ARM64, the recompiler over a runtime meeting
    `NativeRuntime′` (H6) meets the invariant `Invoke` contract on the native memory. Only other
    hypothesis: `h64`. -/
theorem invokeRefinesInv_recomp_arm64 {R : Type} (rtI : psi_m.Runtime R)
    (hrt : NativeRuntime' target rtI) (h64 : 2 ^ 32 < Usize.max) :
    Refines.JamAccumulate.InvokeRefinesInv
      (invoke.Recomp.Insts.Jam_accumulateInvokeInvokeNativeMem rtI) nativeRel :=
  invokeRefinesInv_recomp target rtI hrt (compilerOK_arm64 h64) h64

end Recomp.Arm64
