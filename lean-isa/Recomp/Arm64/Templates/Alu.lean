import Recomp.Arm64.Target

/-!
# ARM64 ALU templates (group 2a)

Assembly-level templates for jam-lean's `threeRegAlu`, `twoRegImmAlu` and `twoRegAlu` rows, and
their `TemplateOKAsmOn` lemmas. DRAFT: statements only so far.
-/

namespace Recomp.Arm64

open RecompilerCore

/-! ## Instruction builders (LNSym's decoded forms) -/

/-- `ADD Xd, Xn, Xm` (shifted register, LSL #0, 64-bit, no flags). -/
def addReg (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- `B` by a word offset (imm26, ±128 MiB). -/
def bImm (imm26 : BitVec 26) : ArmInst :=
  .BR (.Uncond_branch_imm { op := 0#1, imm26 := imm26 })

/-- Continue at `target` from `here`: nothing if it is the next address (fallthrough), else one
    `B`. DRAFT: the long form through X16 for distances beyond ±128 MiB is still to come
    (shared with the encoder child's branch-form choice). -/
def gotoFrom (here target : BitVec 64) : List ArmInst :=
  if target = here then [] else [bImm ((target - here).extractLsb' 2 26)]

/-- The template body for one ALU row (without the continuation). -/
def aluBody : PVM.Instr → List ArmInst
  | .threeReg .add64 a b d => [addReg (regMap d) (regMap a) (regMap b)]
  | _ => []

/-- The ALU template: the body, then continue at `contAddr`. -/
def emitAlu (c : Ctx) : List ArmInst :=
  let body := aluBody c.ins
  body ++ gotoFrom (c.layout.entryL c.i + BitVec.ofNat 64 (4 * body.length)) c.contAddr

/-- The rows covered so far. -/
def AluRows (ins : PVM.Instr) : Prop := ∃ a b d, ins = .threeReg .add64 a b d

/-- **`add_64`, statement.** For every backend `B` (only its stubs and panic stub appear) and every
    context the compiler can produce for an `add_64`, `emitAlu` placed at `entryL i` implements
    one gas-free Ψ₁ step. -/
def add64_templateOKAsm : Prop := ∀ B : Backend, TemplateOKAsmOn B AluRows emitAlu

end Recomp.Arm64
