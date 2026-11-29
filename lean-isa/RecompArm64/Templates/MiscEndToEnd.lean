import RecompArm64.EndToEnd
import RecompArm64.Templates.MiscRust

/-!
# The end-to-end ARM64 theorem with group 2d's obligations discharged

`arm64_compile_correct_of_mem_ctl`: `arm64_compile_correct_of_groups` with `CodeSub`,
`ChargeTemplateOK` and `StubsOK` supplied by group 2d (`Recomp.Arm64.MiscRust.codeSub`,
`chargeTemplateOK`, `stubsOK`). Only the memory rows' and control rows' template obligations remain.
-/

namespace Recomp.Arm64

open Aeneas Aeneas.Std WP jam_recomp_arm64 Refines.JamRecompArm64 RecompilerCore Bridge.Recomp

theorem arm64_compile_correct_of_mem_ctl
    (hmem : TemplateOKOn arm64Backend (fun ins => Spec.Pvm.isMemRow ins = true))
    (hctl : TemplateOKOn arm64Backend (fun ins => Spec.Recomp.isCtrl ins = true))
    (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      CallSimulation target (place (moduleOf m) b) (Bridge.Pvm.byteArray blob) ⦄ :=
  arm64_compile_correct_of_groups MiscRust.codeSub hmem hctl MiscRust.chargeTemplateOK
    MiscRust.stubsOK blob h64

end Recomp.Arm64
