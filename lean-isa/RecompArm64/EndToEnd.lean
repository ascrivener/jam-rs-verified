import RecompArm64.Target
import RecompArm64.Templates.AluRust
import Spec.JamPvm.ExecMem
import Spec.Recomp.Control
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

/-- Every instruction is an ALU row, a memory row or a control row. This is the partition
    `templates::group` dispatches on: memory rows (`is_mem_instr`) go to group 1, control rows to
    group 2 (it includes `ecalli`, `trap` and `fallthrough`), and all the rest to the ALU group 0. -/
theorem rows_cover (ins : PVM.Instr) :
    AluRows ins ∨ Spec.Pvm.isMemRow ins = true ∨ Spec.Recomp.isCtrl ins = true := by
  cases ins with
  | threeReg op a b d => exact .inl (.inl ⟨op, a, b, d, by cases op <;> decide, rfl⟩)
  | twoReg op d a => exact .inl (.inr (.inl ⟨op, d, a, by cases op <;> decide, rfl⟩))
  | twoRegImm op a b x =>
    cases op <;> first
      | exact .inr (.inl rfl)
      | exact .inl (.inr (.inr (.inl ⟨_, a, b, x, by decide, rfl⟩)))
  | regImm op a x =>
    cases op <;> first
      | exact .inr (.inl rfl)
      | exact .inr (.inr rfl)
      | exact .inl (.inr (.inr (.inr ⟨a, x, .inl rfl⟩)))
  | regExtImm op a x => cases op; exact .inl (.inr (.inr (.inr ⟨a, x, .inr rfl⟩)))
  | _ => first | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- Three groups' obligations give `TemplateOK` (by `rows_cover`). -/
theorem templateOK_of_alu_mem_ctl {B : Backend} (h₁ : TemplateOKOn B AluRows)
    (h₂ : TemplateOKOn B (fun ins => Spec.Pvm.isMemRow ins = true))
    (h₃ : TemplateOKOn B (fun ins => Spec.Recomp.isCtrl ins = true)) : TemplateOK target B := by
  rw [templateOK_iff_on]
  intro L P i c _ hc
  rcases rows_cover c.ins with h | h | h
  · exact h₁ L P i c h hc
  · exact h₂ L P i c h hc
  · exact h₃ L P i c h hc

/-- The ALU group discharged (`alu_templateOK`, 2a). The memory rows' and control rows' template
    obligations (`hmem`, `hctl`), `ChargeTemplateOK`, `StubsOK` and `CodeSub` stay hypotheses until
    those groups land; each is pending. -/
theorem arm64_compile_correct_of_groups (hsub : CodeSub target)
    (hmem : TemplateOKOn arm64Backend (fun ins => Spec.Pvm.isMemRow ins = true))
    (hctl : TemplateOKOn arm64Backend (fun ins => Spec.Recomp.isCtrl ins = true))
    (hCh : ChargeTemplateOK target arm64Backend) (hS : StubsOK target arm64Backend)
    (blob : Slice U8) (h64 : 2 ^ 32 < Usize.max) :
    compile.compile blob ⦃ m => ∀ b, BasesOK (moduleOf m) b →
      CallSimulation target (place (moduleOf m) b) (Bridge.Pvm.byteArray blob) ⦄ :=
  arm64_compile_correct hsub (templateOK_of_alu_mem_ctl alu_templateOK hmem hctl) hCh hS blob h64

end Recomp.Arm64
