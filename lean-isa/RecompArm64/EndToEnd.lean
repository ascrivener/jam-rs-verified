import RecompArm64.Target
import RecompArm64.Templates.AluRust
import Refines.JamRecompArm64.CompileSpec
import Recomp.Core.Core
import Recomp.Core.Backend
import Recomp.Core.Simulation

/-!
# The end-to-end ARM64 theorem (docs/recompiler-core.md §10)

`arm64_compile_correct`: for every blob, on a 64-bit target, the Rust compiler returns a module.
Placed at any bases the runtime accepts and entered through the entry stub (`Called`), that module
runs to its first return in a state related to jam-lean's Ψ result, up to GP's equality of RAM
(`Equiv32`, decision D1). It covers every blob, not only valid ones: rejected blobs give Ψ's panic.

The per-target obligations are hypotheses here:
- `CodeSub` (2d, #88);
- `TemplateOK`, assembled from the groups by `templateOK_of_groups`;
- `ChargeTemplateOK` and `StubsOK` (misc, 2d).

The hypothesis-free form, with every group discharged, comes once those land.

**Not proved here:**
- the host loop Ψ_H around the native call (`psiH_native_correct`);
- that the Rust runtime's relocation equals `place` (piece 4);
- LNSym's fidelity to the CPU (trusted; cross-checked by sail-arm and hardware co-sim);
- Ψ_M / accumulation integration.
-/

namespace Recomp.Arm64

open Aeneas Aeneas.Std WP jam_recomp_arm64 Refines.JamRecompArm64 RecompilerCore Bridge.Recomp

/-- The groups' obligations give `TemplateOK`, when every instruction falls into some group. -/
theorem templateOK_of_groups {B : Backend} {R₁ R₂ R₃ R₄ : PVM.Instr → Prop}
    (h₁ : TemplateOKOn B R₁) (h₂ : TemplateOKOn B R₂) (h₃ : TemplateOKOn B R₃)
    (h₄ : TemplateOKOn B R₄) (cover : ∀ ins, R₁ ins ∨ R₂ ins ∨ R₃ ins ∨ R₄ ins) :
    TemplateOK target B := by
  rw [templateOK_iff_on]
  intro L P i c _ hc
  rcases cover c.ins with h | h | h | h
  · exact h₁ L P i c h hc
  · exact h₂ L P i c h hc
  · exact h₃ L P i c h hc
  · exact h₄ L P i c h hc

/-- **`arm64_compile_correct`**: under the per-target obligations, for every blob on a 64-bit target,
    `compile` returns a module whose placement at any accepted bases simulates `PVM.psi` from the
    entry stub to the first return. -/
theorem arm64_compile_correct (hsub : CodeSub target)
    (hT : TemplateOK target arm64Backend) (hCh : ChargeTemplateOK target arm64Backend)
    (hS : StubsOK target arm64Backend) (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      CallSimulation target (place (moduleOf m) b) (Bridge.Pvm.byteArray blob) ⦄ := by
  apply spec_mono (Lay.compile_spec blob h64)
  intro m hm b hb
  obtain ⟨hob, hcall⟩ := obligations_of_backend arm64Backend _ hsub (hm b hb) hT hCh hS
  exact call_simulation _ hcall (core_simulation_holds _ hob)

/-- The ALU group discharged (`alu_templateOK`, 2a). The memory, control and misc template
    obligations (`hmem`, `hctl`, `hmisc` over their row predicates, with `cover`), `ChargeTemplateOK`,
    `StubsOK` and `CodeSub` stay hypotheses until those groups land; each is pending. -/
theorem arm64_compile_correct_of_groups {Rm Rc Rx : PVM.Instr → Prop} (hsub : CodeSub target)
    (hmem : TemplateOKOn arm64Backend Rm) (hctl : TemplateOKOn arm64Backend Rc)
    (hmisc : TemplateOKOn arm64Backend Rx) (cover : ∀ ins, AluRows ins ∨ Rm ins ∨ Rc ins ∨ Rx ins)
    (hCh : ChargeTemplateOK target arm64Backend) (hS : StubsOK target arm64Backend)
    (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      CallSimulation target (place (moduleOf m) b) (Bridge.Pvm.byteArray blob) ⦄ :=
  arm64_compile_correct hsub
    (templateOK_of_groups alu_templateOK hmem hctl hmisc cover) hCh hS blob h64

end Recomp.Arm64
