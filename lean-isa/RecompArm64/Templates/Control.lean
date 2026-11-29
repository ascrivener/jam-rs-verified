import RecompArm64.Insts
import RecompArm64.StubSpec
import Spec.Recomp.Control

/-!
# ARM64 control-flow templates (group 2c): statements for review

Proved in `ControlOK.lean` (docs/recomp-control.md). Rows: `trap`,
`fallthrough`, `unlikely`, `ecalli`, `jump`, `jump_ind`, `load_imm_jump`, `load_imm_jump_ind`, the
ten `branch_*_imm` rows and the six two-register branches.

* `PanicOK`, `ExitOK` (`RecompArm64/StubSpec.lean`, group 2d): the contracts of the two shared stubs, agreed
  with 2b.
* `ControlCtxOK`: the stub addresses are 4-aligned code addresses.
* `emitControl`: the template of every control row.
* `ControlTemplateOK`: frozen `TemplateOK` restricted to the control rows, at assembly level (as
  2a's `TemplateOKAsmOn`), plus the hypotheses above. The conclusion is the core's `InstrPost`,
  unchanged.
-/

namespace Recomp.Arm64.Control

open RecompilerCore

/-! ## What the templates assume beyond `TemplateOK` -/

/-- **ControlCtxOK**: the two stub addresses the control templates branch to are 4-aligned code
    addresses (`B`/`B.cond` need a word offset). Every other layout fact they use is in the
    interface's `CtxFor` (#76). Discharged at integration from the concrete stub offsets. -/
def ControlCtxOK (L : Layout) (panicStub exitStub : BitVec 64) : Prop :=
  L.InCode panicStub ∧ L.InCode exitStub

/-! ## Instructions (LNSym's decoded form) -/

/-- `B` by a word offset (imm26). -/
def bImm (imm26 : BitVec 26) : ArmInst :=
  .BR (.Uncond_branch_imm { op := 0#1, imm26 := imm26 })

/-- The `B` offset field for a byte offset `δ`. -/
def bField (δ : BitVec 64) : BitVec 26 := δ.extractLsb' 2 26

/-- `B.cond` by a word offset (imm19). -/
def bCond (cond : BitVec 4) (imm19 : BitVec 19) : ArmInst :=
  .BR (.Cond_branch_imm { imm19 := imm19, o0 := 0#1, cond := cond })

/-- `ADD Wd, Wn, Wm` (32-bit): `Xd := zeroExtend (Wn + Wm)`. -/
def addRegW (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 0#1, op := 0#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- `SUB Xd, Xn, #imm12` (64-bit, no flags). -/
def subImm (d n : BitVec 5) (imm12 : BitVec 12) : ArmInst :=
  .DPI (.Add_sub_imm { sf := 1#1, op := 1#1, S := 0#1, sh := 0#1, imm12 := imm12, Rn := n, Rd := d })

/-- `ADD Xd, Xn, #imm12` (64-bit, no flags). -/
def addImm (d n : BitVec 5) (imm12 : BitVec 12) : ArmInst :=
  .DPI (.Add_sub_imm { sf := 1#1, op := 0#1, S := 0#1, sh := 0#1, imm12 := imm12, Rn := n, Rd := d })

/-- `ORR Xd, XZR, Xm, <shift> #k`: 0 LSL, 1 LSR. -/
def orrShift (shift : BitVec 2) (d m : BitVec 5) (k : BitVec 6) : ArmInst :=
  .DPR (.Logical_shifted_reg
    { sf := 1#1, opc := 1#2, shift := shift, N := 0#1, Rm := m, imm6 := k, Rn := 31#5, Rd := d })

/-- `LDR Xt, [Xn, Xm]` (register offset, LSL #0). -/
def ldrXReg (t n m : BitVec 5) : ArmInst :=
  .LDST (.Reg_reg_offset (Reg_reg_offset_cls.mk 3#2 0b111#3 0#1 0#2 1#2 1#1 m 0b011#3 0#1 0b10#2 n t))

/-- `BR Xn`. -/
def brReg (n : BitVec 5) : ArmInst :=
  .BR (.Uncond_branch_reg { opc := 0b0000#4, op2 := 0b11111#5, op3 := 0#6, Rn := n, op4 := 0#5 })

/-- `ADR Xd, #0`: `Xd := pc`. -/
def adr0 (d : BitVec 5) : ArmInst :=
  .DPI (.PC_rel_addressing { op := 0#1, immlo := 0#2, immhi := 0#19, Rd := d })

/-- The `B.cond` field for a byte offset. -/
def condField (δ : BitVec 64) : BitVec 19 := δ.extractLsb' 2 19

/-- The far jump (approved C-e): `ADR X16, #0 ; movConst X17, (t − here) ; ADD X16, X16, X17 ;
    BR X16`. Any distance; the bytes depend only on the offset. -/
def jumpFar (here t : BitVec 64) : List ArmInst :=
  [adr0 (X 16)] ++ movConst (X 17) (t - here) ++ [addReg (X 16) (X 16) (X 17), brReg (X 16)]

/-- An unconditional jump from `here` to `t` (decision D7): `B` when the code is near (≤ 1 MiB),
    else the far form. Fixed length per `near`. -/
def jumpTo (near : Bool) (here t : BitVec 64) : List ArmInst :=
  if near then [bImm (bField (t - here))] else jumpFar here t

/-- The negation of a condition code (flip bit 0). -/
def negCond (cond : BitVec 4) : BitVec 4 := cond ^^^ 1#4

/-- A two-way branch from `here`: to `t` if `cond`, else to `e`. Near: `B.cond t ; B e`. Far:
    `B.!cond +32 ; jumpFar t ; jumpFar e`. -/
def branch2 (near : Bool) (here : BitVec 64) (cond : BitVec 4) (t e : BitVec 64) : List ArmInst :=
  if near then [bCond cond (condField (t - here)), bImm (bField (e - (here + 4#64)))]
  else [bCond (negCond cond) (BitVec.ofNat 19 8)] ++ jumpFar (here + 4#64) t ++
    jumpFar (here + 32#64) e

/-! ## The templates -/

/-- The ARM64 condition for a register-immediate branch (`Spec.Pvm.regImmBranchCond_eq`). -/
def immCond : PVM.RegImmOffsetOp → BitVec 4
  | .loadImmJump => 0b1110#4      -- unused
  | .branchEqImm => 0b0000#4      -- EQ
  | .branchNeImm => 0b0001#4      -- NE
  | .branchLtUImm => 0b0011#4     -- LO
  | .branchLeUImm => 0b1001#4     -- LS
  | .branchGeUImm => 0b0010#4     -- HS
  | .branchGtUImm => 0b1000#4     -- HI
  | .branchLtSImm => 0b1011#4     -- LT
  | .branchLeSImm => 0b1101#4     -- LE
  | .branchGeSImm => 0b1010#4     -- GE
  | .branchGtSImm => 0b1100#4     -- GT

/-- The ARM64 condition for a two-register branch (`Spec.Pvm.twoRegBranchCond_eq`). -/
def regCond : PVM.TwoRegOffsetOp → BitVec 4
  | .branchEq => 0b0000#4
  | .branchNe => 0b0001#4
  | .branchLtU => 0b0011#4
  | .branchLtS => 0b1011#4
  | .branchGeU => 0b0010#4
  | .branchGeS => 0b1010#4

/-- 2^32 − 2^16, the halt address. -/
def haltAddr : Nat := 2 ^ 32 - 2 ^ 16

/-- **djump** on the address register `r` plus `y` (both djump rows), with `pre` run after the
    address is in X13 (for `load_imm_jump_ind`, the write of φ_A, which happens before the
    jump decides, as jam-lean's `exec_loadImmJumpInd` reads the *old* φ_B).

```
  MOVZ X14, y[15:0] ; MOVK X14, y[31:16], LSL 16
  ADD  W13, Wr, W14                  ; X13 = a = (φ_r + y) mod 2^32
  pre                                 ; (load_imm_jump_ind: φ_A := x)
  MOVZ X14, #0xFFFF, LSL 16 ; CMP X13, X14 ; B.EQ halt
  ORR  X14, XZR, X13, LSR #1 ; ADD X15, X14, X14
  CMP  X13, X15 ; B.NE panic          ; a odd
  SUB  X14, X14, #1                   ; k = a/2 − 1 (2^64 − 1 when a = 0)
  movConst X15, |𝐣|
  CMP  X14, X15 ; B.HS panic          ; k ≥ |𝐣|: a = 0 or a > 2|𝐣|
  ORR  X14, XZR, X14, LSL #3
  LDR  X16, [X22, X14]                ; the table entry: entryC 𝐣_k or the panic stub
  BR   X16
halt:
  MOVZ X13, #1 ; MOVZ X14, #0 ; MOVZ X15, #0 ; jumpTo exit
panic:
  jumpTo panicStub
```
-/
def djTail (near : Bool) (panicStub exitStub d : BitVec 64) (len : Nat) : List ArmInst :=
  let panicAt := 20 + (jumpTo near 0 0).length
  [movz (X 14) 1 0xFFFF#16, cmpReg (X 13) (X 14), bCond 0b0000#4 (BitVec.ofNat 19 15),
   orrShift 1#2 (X 14) (X 13) 1#6, addReg (X 15) (X 14) (X 14), cmpReg (X 13) (X 15),
   bCond 0b0001#4 (BitVec.ofNat 19 (panicAt - 6)),
   subImm (X 14) (X 14) 1#12] ++
  movConst (X 15) (BitVec.ofNat 64 len) ++
  [cmpReg (X 14) (X 15), bCond 0b0010#4 (BitVec.ofNat 19 (panicAt - 13)),
   orrShift 0#2 (X 14) (X 14) 3#6, ldrXReg (X 16) djumpBaseReg (X 14), brReg (X 16)] ++
  [movz (X 13) 0 1#16, movz (X 14) 0 0#16, movz (X 15) 0 0#16] ++
  jumpTo near (d + 80#64) exitStub ++
  jumpTo near (d + BitVec.ofNat 64 (4 * panicAt)) panicStub

/-- The djump sequence: the address into X13, then `pre`, then `djTail` (whose word offsets
    count from its own start, at `base + 4|head|`). -/
def djumpCode (near : Bool) (panicStub exitStub base : BitVec 64) (len : Nat) (r : BitVec 5)
    (y : BitVec 64) (pre : List ArmInst) : List ArmInst :=
  let head := [movz (X 14) 0 (y.extractLsb' 0 16), movk (X 14) 1 (y.extractLsb' 16 16),
    addRegW (X 13) r (X 14)] ++ pre
  head ++ djTail near panicStub exitStub (base + BitVec.ofNat 64 (4 * head.length)) len

/-- **The control template** for context `c`, with the panic stub `panicStub` and the exit
    stub `exitStub`. `near` is decided from the code size, as the backend does. A static branch
    whose target is the panic stub (jam-lean's `branch` panics) has both arms at the panic stub. -/
def emitControl (panicStub exitStub : Layout → BitVec 64) (c : Ctx) : List ArmInst :=
  let L := c.layout
  let near := decide (L.code.length ≤ 2 ^ 20)
  let here := L.entryL c.i
  let p := panicStub L
  let els := if c.target = p then p else c.contAddr
  match c.ins with
  | .noArgs .trap => jumpTo near here p
  | .noArgs .fallthrough => jumpTo near here c.target
  | .noArgs .unlikely => [movz (X 13) 0 0#16]   -- one step, then the next template
  | .oneImm .ecalli x =>
      movConst (X 14) x.toBitVec ++ [movz (X 13) 0 5#16] ++
      movConst (X 15) (BitVec.ofNat 64 c.i) ++ jumpTo near (here + 36#64) (exitStub L)
  | .oneOffset .jump _ => jumpTo near here c.target
  | .regImmOffset .loadImmJump a x _ =>
      movConst (regMap a) x.toBitVec ++ jumpTo near (here + 16#64) c.target
  | .regImmOffset op a x _ =>
      movConst (X 14) x.toBitVec ++ [cmpReg (regMap a) (X 14)] ++
      branch2 near (here + 20#64) (immCond op) c.target els
  | .twoRegOffset op a b _ =>
      [cmpReg (regMap a) (regMap b)] ++ branch2 near (here + 4#64) (regCond op) c.target els
  | .regImm .jumpInd a y =>
      djumpCode near p (exitStub L) here L.djumpTable.length (regMap a) y.toBitVec []
  | .twoRegTwoImm .loadImmJumpInd a b x y =>
      djumpCode near p (exitStub L) here L.djumpTable.length (regMap b) y.toBitVec
        (movConst (regMap a) x.toBitVec)
  | _ => []

/-! ## The obligation -/

/-- **ControlTemplateOK**: frozen `TemplateOK` for the control rows, at assembly level (as 2a's
    `TemplateOKAsmOn`), given `ControlCtxOK` and the two stub contracts. The two layout facts
    about the template's own addresses (none is the return address; the template lies inside
    the code) are what `CodeHas` and `ExitOutsideCode` give at byte level. -/
def ControlTemplateOK (B : Backend) (exitStub : Layout → BitVec 64) : Prop :=
  ∀ (L : Layout) P i c, Spec.Recomp.isCtrl c.ins = true → CtxFor L (B.panicStub L) P i c →
    (∀ k, k < (emitControl B.panicStub exitStub c).length →
      L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) →
    (L.entryL i - L.codeBase).toNat + 4 * (emitControl B.panicStub exitStub c).length ≤
      L.code.length →
    L.CodeHas (B.stubBase L) (B.stubs L) → ExitOutsideCode L → LayoutDisjoint L →
    L.InCode (B.stubBase L) → i < 2 ^ 32 →
    (c.term = false →
      c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitControl B.panicStub exitStub c).length)) →
    ControlCtxOK L (B.panicStub L) (exitStub L) →
    PanicOK L (B.panicStub L) → ExitOK L (exitStub L) →
    ∀ s gas φ μ, AsmAt s (L.entryL i) (emitControl B.panicStub exitStub c) →
      StubsAt target L B s → AtPvm target L s i gas true φ μ →
      ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s)

end Recomp.Arm64.Control
