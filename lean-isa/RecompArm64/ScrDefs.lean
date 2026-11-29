import RecompArm64.Insts
import RecompArm64.Popcount

/-!
# Scratch-only instructions (for the population-count template)

`ScrInst`: an instruction that writes one of X13–X15 as a function of `Xa` and the three scratch
registers. `popList` is the SWAR body of `templates::alu::popcount_x13` without its final `LSR`.
The run lemma (`scr_run`) and each instruction's step lemma are in `Templates/Alu.lean`.
-/

namespace Recomp.Arm64

/-- The scratch registers X13–X15. -/
abbrev Tri := BitVec 64 × BitVec 64 × BitVec 64

def tri (s : ArmState) : Tri := (read_gpr 64 scratch0 s, read_gpr 64 scratch1 s, read_gpr 64 scratch2 s)

/-- An instruction that writes one scratch register from the scratch registers and `Xa`. -/
structure ScrInst where
  i : ArmInst
  d : BitVec 5
  f : BitVec 64 → Tri → BitVec 64

def ScrInst.upd (x : ScrInst) (xa : BitVec 64) (t : Tri) : Tri :=
  if x.d = scratch0 then (x.f xa t, t.2.1, t.2.2)
  else if x.d = scratch1 then (t.1, x.f xa t, t.2.2) else (t.1, t.2.1, x.f xa t)

structure ScrInst.OK (ra : BitVec 5) (x : ScrInst) : Prop where
  dst : x.d = scratch0 ∨ x.d = scratch1 ∨ x.d = scratch2
  step : ∀ s, RegWrite s (exec_inst x.i s) x.d (x.f (read_gpr 64 ra s) (tri s))

/-- The value of scratch register `r` in a triple. -/
def pick (r : BitVec 5) (t : Tri) : BitVec 64 :=
  if r = scratch0 then t.1 else if r = scratch1 then t.2.1 else t.2.2

def iOrrA (ra : BitVec 5) : ScrInst := ⟨logReg 1 0 scratch0 xzr ra, scratch0, fun xa _ => xa⟩
def iMovz (r : BitVec 5) (k : BitVec 16) : ScrInst := ⟨movz r 0 k, r, fun _ _ => k.setWidth 64⟩
def iMovz' (r : BitVec 5) (k : BitVec 16) : ScrInst :=
  ⟨movz r 0 k, r, fun _ _ => BitVec.partInstall 0 16 k 0#64⟩
def iMovk (r : BitVec 5) (hw : BitVec 2) (n : Nat) (v : BitVec 16) : ScrInst :=
  ⟨movk r hw v, r, fun _ t => BitVec.partInstall n 16 v (pick r t)⟩
def iLsr (d n m : BitVec 5) : ScrInst :=
  ⟨shiftV 0b001001#6 d n m, d, fun _ t => pick n t >>> ((pick m t).toNat % 64)⟩
def iLslA (d ra m : BitVec 5) : ScrInst :=
  ⟨shiftV 0b001000#6 d ra m, d, fun xa t => xa <<< ((pick m t).toNat % 64)⟩
def iAnd (d n m : BitVec 5) : ScrInst := ⟨logReg 0 0 d n m, d, fun _ t => pick n t &&& pick m t⟩
def iSub (d n m : BitVec 5) : ScrInst := ⟨subReg d n m, d, fun _ t => pick n t - pick m t⟩
def iAdd (d n m : BitVec 5) : ScrInst := ⟨addReg d n m, d, fun _ t => pick n t + pick m t⟩
def iMul (d n m : BitVec 5) : ScrInst := ⟨madd d n m xzr, d, fun _ t => pick n t * pick m t⟩
def iConst (r : BitVec 5) (c : BitVec 64) : List ScrInst :=
  [iMovz' r (c.extractLsb' 0 16), iMovk r 1 16 (c.extractLsb' 16 16), iMovk r 2 32 (c.extractLsb' 32 16),
    iMovk r 3 48 (c.extractLsb' 48 16)]

/-- The SWAR body after X13 holds the value (`popcount_x13` without its final `LSR`). -/
def popList : List ScrInst :=
  [iMovz scratch1 1#16, iLsr scratch2 scratch0 scratch1] ++ iConst scratch1 Pop.M1 ++
  [iAnd scratch2 scratch2 scratch1, iSub scratch0 scratch0 scratch2, iMovz scratch1 2#16,
    iLsr scratch2 scratch0 scratch1] ++ iConst scratch1 Pop.M2 ++
  [iAnd scratch2 scratch2 scratch1, iAnd scratch0 scratch0 scratch1, iAdd scratch0 scratch0 scratch2,
    iMovz scratch1 4#16, iLsr scratch2 scratch0 scratch1, iAdd scratch0 scratch0 scratch2] ++
  iConst scratch1 Pop.M4 ++ [iAnd scratch0 scratch0 scratch1] ++ iConst scratch1 Pop.K ++
  [iMul scratch0 scratch0 scratch1, iMovz scratch1 56#16]

end Recomp.Arm64
