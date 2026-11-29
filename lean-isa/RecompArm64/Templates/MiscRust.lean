import RecompArm64.Templates.MiscCharge
import RecompArm64.Encode
import Refines.JamRecompArm64.Misc
import Refines.JamRecompArm64.Backend

/-!
# The Rust stub group emits the proved assembly (group 2d)

* `stubs_wf`, `stubs_lnsym`: every instruction of the Rust stubs (`Refines.JamRecompArm64.Misc.stubsList`)
  is well formed and decodes (`lnsymOf`) to `callAsm ++ panicAsm ++ exitAsm`.
-/

namespace Recomp.Arm64.MiscRust

open Aeneas Aeneas.Std Result jam_recomp_arm64 Refines.JamRecompArm64 Recomp.Arm64 Recomp.Arm64.Misc

/-- The decoded LNSym instruction of an encoder instruction, when it is well formed. -/
def lnsymOpt (x : encode.Inst) : Option ArmInst :=
  if h : x.WF then some (RecompArm64.Encode.lnsymOf ⟨x, h⟩) else none

theorem stubs_lnsym :
    Misc.stubsList.map lnsymOpt = (callAsm ++ panicAsm ++ exitAsm).map some := by
  simp [Misc.stubsList, Misc.callList, Misc.panicList, Misc.exitList, Misc.ctxI, Misc.movI,
    lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf, callAsm, panicAsm, exitAsm, callLd,
    exitSt1, exitSt2, ldrP, strP, ldrCtx, strCtx, ldstX, movz, lsrImm, brReg,
    Encode.sizeBv, Encode.ldstBv, Encode.regBv, Encode.movBv, Encode.hwBv, Encode.sfBv,
    Encode.logicBv, Encode.shiftBv, Encode.bitBv, Encode.brBv, X]

end Recomp.Arm64.MiscRust
