import RecompArm64.Templates.ControlDjump

/-!
# Group 2c: the control templates meet `ControlTemplateOK`

`controlTemplateOK`: for every backend and exit stub address, every control row's template
(`emitControl`) implements jam-lean's gas-free step, given the approved layout facts
(`ControlCtxOK`) and the two stub contracts (`PanicOK`, `ExitOK`). Kernel-only.
-/

namespace Recomp.Arm64.Control

open RecompilerCore

theorem controlTemplateOK (B : Backend) (exitStub : Layout → BitVec 64) :
    ControlTemplateOK B exitStub := by
  intro L P i c hctrl hctx hexit hin _hstubs _hout hdis _hsb _hi hcont hcc hP hE s gas φ μ hasm _hst hat
  have h : Hyps B exitStub L P i c s gas φ μ :=
    ⟨hctrl, hctx, hexit, hin, hcont, hdis, hcc, hP, hE, hasm, hat⟩
  cases hins : c.ins with
  | noArgs o =>
    cases o
    · exact trap_ok h hins
    · exact fallthrough_ok h hins
    · exact unlikely_ok h hins
  | oneImm o x => cases o; exact ecalli_ok h x hins
  | oneOffset o x => cases o; exact jump_ok h x hins
  | regImm o a y =>
    cases o <;> first
      | exact jumpInd_ok h a y hins
      | (rw [hins] at hctrl; simp [Spec.Recomp.isCtrl] at hctrl)
  | regImmOffset o a x y =>
    by_cases ho : o = .loadImmJump
    · subst ho; exact loadImmJump_ok h a x y hins
    · exact branchImm_ok h o ho a x y hins
  | twoRegOffset o a b y => exact branchReg_ok h o a b y hins
  | twoRegTwoImm o a b x y => cases o; exact loadImmJumpInd_ok h a b x y hins
  | _ => rw [hins] at hctrl; simp [Spec.Recomp.isCtrl] at hctrl

end Recomp.Arm64.Control
