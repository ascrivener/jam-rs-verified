import RecompArm64.EndToEndFinal
import Refines.JamRecompRt.HostLoop

/-!
# The native host loop on ARM64 (piece 4)

`psi_h_native_arm64`: `psi_h_native_spec` for the ARM64 target, with the module's `CallSimulation`
discharged by `arm64_compile_correct'`. For every blob, on a 64-bit target: compile it, place it at
bases `place` accepts, and run the native host loop with a call meeting `NativeCall′` (trusted, H6)
and a handler meeting `HostRefinesWith` (H7). The result is jam-lean's Ψ*_H.
-/

namespace Recomp.Arm64

open Aeneas Aeneas.Std WP jam_recomp_arm64 jam_recomp_rt Refines.JamRecompArm64 RecompilerCore
open Bridge.Recomp Bridge.RecompRt Bridge.Pvm Refines.JamRecompRt

theorem psi_h_native_arm64 {C H : Type} (callI : host_loop.Call C) (blob : Slice U8)
    (m : jam_recomp_arm64.module.Module) (hm : compile.compile blob = .ok m)
    (b : place.Bases) (pl : place.Placed) (hpl : place.place m b = .ok (some pl))
    (hcall : NativeCall' target (Refines.JamRecompArm64.place (moduleOf m) (basesOf b)) callI)
    (hi : jam_pvm.psi_h.Host H native_mem.NativeMem) (f : PVM.HostFn H) (hf : f.GasNonIncreasing)
    (hhost : HostRefinesWith hi nativeRel f)
    (c : C) (ctx : host_loop.Ctx) (mem : native_mem.NativeMem) (μ : PVM.Memory) (hμ : nativeRel mem μ)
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
  have hps := place_spec m b
  rw [hpl, WP.spec_ok] at hps
  exact psi_h_native_spec target callI m b pl hpl hcall hi f hf hhost blob (hc _ hps.1) c ctx mem μ hμ
    i gas ch regs x h64

end Recomp.Arm64
