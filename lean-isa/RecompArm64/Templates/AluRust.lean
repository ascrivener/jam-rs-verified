import RecompArm64.Templates.Alu
import RecompArm64.Encode
import Refines.JamRecompArm64.Encode
import Refines.JamRecompArm64.Backend
import Refines.JamRecompArm64.Alu

/-!
# The Rust ALU templates emit the proved template (`alu_templateOK`)

The Aeneas translation of `crates/jam-recomp-arm64/src/templates/alu.rs` is related to the
assembly-level template `emitAlu` of `Templates/Alu.lean`:

* `body_lnsym`: for every Rust instruction whose jam-lean image (`Bridge.Pvm.Instr.toLean`) is a
  covered row, `templates.alu.body` returns `ok v`, every instruction of `v` is well formed and
  `lnsymOf` maps `v` to `aluBody`, instruction by instruction.
* `emit_facts`: so `arm64Backend.emitInstr c` is the little-endian encoding (`encWord`, via
  `encode_spec`) of instructions decoding to `emitAlu c`.
* `alu_templateOK`: with `alu_templateOKAsm` and `templateOKOn_of_asm`, the ARM64 backend meets
  `TemplateOK` on `AluRows`. No hypotheses.
-/

namespace Recomp.Arm64.AluRust

open Aeneas Aeneas.Std Result jam_recomp_arm64 Refines.JamRecompArm64

/-- The decoded LNSym instruction of an encoder instruction, when it is well formed. -/
def lnsymOpt (x : encode.Inst) : Option ArmInst :=
  if h : x.WF then some (RecompArm64.Encode.lnsymOf ⟨x, h⟩) else none

/-- Pushing onto a short vector. -/
@[simp] theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 16) :
    alloc.vec.Vec.push v x = ok (alloc.vec.Vec.from (v.val ++ [x]) (by simp; scalar_tac)) := by
  obtain ⟨w, hw, hv⟩ := Alu.spec_eq_ok' (alloc.vec.Vec.push_spec v x (by scalar_tac))
  rw [hw]; congr 1; ext1; simp [hv]

/-- The machine register of φ_r. -/
def gprOf : jam_pvm.instr.Reg → encode.Gpr
  | .R0 => .X0 | .R1 => .X1 | .R2 => .X2 | .R3 => .X3 | .R4 => .X4 | .R5 => .X5 | .R6 => .X6
  | .R7 => .X7 | .R8 => .X8 | .R9 => .X9 | .R10 => .X10 | .R11 => .X11 | .R12 => .X12

@[simp] theorem gpr_eq (r : jam_pvm.instr.Reg) : templates.alu.gpr r = ok (gprOf r) := by
  cases r <;> rfl

@[simp] theorem regBv_gprOf (r : jam_pvm.instr.Reg) :
    Refines.JamRecompArm64.Encode.regBv (gprOf r) = regMap (Bridge.Pvm.reg r) := by
  cases r <;> rfl

@[simp] theorem regBv_X13 : Refines.JamRecompArm64.Encode.regBv .X13 = 13 := rfl
@[simp] theorem regBv_X14 : Refines.JamRecompArm64.Encode.regBv .X14 = 14 := rfl
@[simp] theorem regBv_X15 : Refines.JamRecompArm64.Encode.regBv .X15 = 15 := rfl
@[simp] theorem regBv_R31 : Refines.JamRecompArm64.Encode.regBv .R31 = 31 := rfl

theorem half_bv (x y : Std.U64) (s : Nat) (hy : y.val = x.val >>> s) :
    (UScalar.cast .U16 (y &&& 65535#u64)).bv = x.bv.extractLsb' s 16 := by
  apply BitVec.eq_of_toNat_eq
  have := UScalar.cast_val_eq .U16 (y &&& 65535#u64)
  simp only [UScalar.val] at this hy
  rw [this]
  simp [BitVec.extractLsb'_toNat, hy, UScalarTy.numBits]
  rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp

/-- `mov_const` appends MOVZ and three MOVK whose halfwords are those of `x`. -/
theorem mov_const_eq (out : alloc.vec.Vec encode.Inst) (h : out.val.length + 4 < 2 ^ 16)
    (rd : encode.Gpr) (x : Std.U64) :
    ∃ h0 h1 h2 h3 : Std.U16, h0.bv = x.bv.extractLsb' 0 16 ∧ h1.bv = x.bv.extractLsb' 16 16 ∧
      h2.bv = x.bv.extractLsb' 32 16 ∧ h3.bv = x.bv.extractLsb' 48 16 ∧
      ∃ hl, templates.alu.mov_const out rd x = ok (alloc.vec.Vec.from (out.val ++
        [.MovWide .X .Movz .H0 h0 rd, .MovWide .X .Movk .H1 h1 rd, .MovWide .X .Movk .H2 h2 rd,
          .MovWide .X .Movk .H3 h3 rd]) hl) := by
  have hs : ∀ k : Std.I32, 0 ≤ k.val → k.val < 64 →
      ∃ y : Std.U64, x >>> k = ok y ∧ y.val = x.val >>> k.toNat := fun k h0 h1 => by
    obtain ⟨y, hy, h, -⟩ := Alu.spec_eq_ok' (U64.ShiftRight_IScalar_spec x k h0 h1); exact ⟨y, hy, h⟩
  obtain ⟨y1, e1, v1⟩ := hs 16#i32 (by decide) (by decide)
  obtain ⟨y2, e2, v2⟩ := hs 32#i32 (by decide) (by decide)
  obtain ⟨y3, e3, v3⟩ := hs 48#i32 (by decide) (by decide)
  refine ⟨_, _, _, _, half_bv x x 0 (by simp), half_bv x y1 16 v1, half_bv x y2 32 v2,
    half_bv x y3 48 v3, by simp; scalar_tac, ?_⟩
  unfold templates.alu.mov_const
  simp only [e1, e2, e3, lift, bind_ok, templates.alu.movw]
  simp (disch := (simp at h ⊢; omega)) only [push_ok, bind_ok, alloc.vec.Vec.from_val,
    List.append_assoc, List.cons_append, List.nil_append]

theorem u16_eq (h : Std.U16) (v : BitVec 16) (e : h.bv = v) : h = ⟨v⟩ := by
  cases h; simp_all

/-- `mov_const` as its four `MovWide` instructions, halfwords of `x`. -/
@[simp] theorem mov_const_ok (out : alloc.vec.Vec encode.Inst) (h : out.val.length + 4 < 2 ^ 16)
    (rd : encode.Gpr) (x : Std.U64) :
    templates.alu.mov_const out rd x = ok (alloc.vec.Vec.from (out.val ++
      [.MovWide .X .Movz .H0 ⟨x.bv.extractLsb' 0 16⟩ rd, .MovWide .X .Movk .H1 ⟨x.bv.extractLsb' 16 16⟩ rd,
        .MovWide .X .Movk .H2 ⟨x.bv.extractLsb' 32 16⟩ rd, .MovWide .X .Movk .H3 ⟨x.bv.extractLsb' 48 16⟩ rd])
      (by simp; scalar_tac)) := by
  obtain ⟨h0, h1, h2, h3, e0, e1, e2, e3, hl, hm⟩ := mov_const_eq out h rd x
  obtain rfl := u16_eq h0 _ e0; obtain rfl := u16_eq h1 _ e1
  obtain rfl := u16_eq h2 _ e2; obtain rfl := u16_eq h3 _ e3
  exact hm

/-- Evaluating the encoder-to-LNSym bridge on the template's instruction forms. -/
macro "lnsym_simp" : tactic => `(tactic| simp [lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf,
  Refines.JamRecompArm64.Encode.Imm6_zero_val, Refines.JamRecompArm64.Encode.sfBv,
  Refines.JamRecompArm64.Encode.bitBv, Refines.JamRecompArm64.Encode.addShiftBv,
  Refines.JamRecompArm64.Encode.shiftBv, Refines.JamRecompArm64.Encode.logicBv,
  Refines.JamRecompArm64.Encode.shiftvBv, Refines.JamRecompArm64.Encode.divBv,
  Refines.JamRecompArm64.Encode.cselOpBv, Refines.JamRecompArm64.Encode.cselOp2Bv,
  Refines.JamRecompArm64.Encode.condBv, Refines.JamRecompArm64.Encode.movBv,
  Refines.JamRecompArm64.Encode.hwBv, regBv_X13, regBv_X14, regBv_X15, regBv_R31,
  templates.alu.S0, templates.alu.S1, templates.alu.S2, templates.alu.ZR,
  aluBody, Bridge.Pvm.Instr.toLean, Bridge.Pvm.ThreeRegOp.toLean, Bridge.Pvm.TwoRegOp.toLean,
  body3, nat1, addReg, subReg, logReg, madd, shiftV, shiftVW, xzr, cmpReg, csel, divReg, divOpcode,
  msub, csinv, movz, movk, sext32Tail, scratch0, scratch1, scratch2, X, mulh, clzI, rbitI, popList, iConst, iOrrA, iMovz, iMovz', iMovk, iLsr, iLslA, iAnd, iSub, iAdd,
  iMul, Pop.M1, Pop.M2, Pop.M4, Pop.K, divRegW, msubW, cmpRegW, revI, Refines.JamRecompArm64.Encode.revBv,
  RecompArm64.Encode.mulHighOp31])

theorem body_threeReg (op : jam_pvm.instr.ThreeRegOp) (a b d : jam_pvm.instr.Reg)
    (h : AluRows (Bridge.Pvm.Instr.toLean (.ThreeReg op a b d))) :
    ∃ v, templates.alu.body (.ThreeReg op a b d) = ok v ∧
      v.val.map lnsymOpt = (aluBody (Bridge.Pvm.Instr.toLean (.ThreeReg op a b d))).map some := by
  obtain ⟨op', a', b', d', hop, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, he | he⟩ := h <;>
    simp only [Bridge.Pvm.Instr.toLean, PVM.Instr.threeReg.injEq, reduceCtorEq] at he
  obtain ⟨rfl, -, -, -⟩ := he
  cases op <;> simp [Bridge.Pvm.ThreeRegOp.toLean, threeRegCovered] at hop <;>
  · simp [templates.alu.body, templates.alu.body3, templates.alu.add_reg, templates.alu.cmp,
      templates.alu.movw, templates.alu.shiftv, templates.alu.logic, templates.alu.mul_add,
      templates.alu.csel, templates.alu.sext32_tail, templates.alu.rem32, templates.alu.div32]
    lnsym_simp

theorem body_twoReg (op : jam_pvm.instr.TwoRegOp) (d a : jam_pvm.instr.Reg)
    (h : AluRows (Bridge.Pvm.Instr.toLean (.TwoReg op d a))) :
    ∃ v, templates.alu.body (.TwoReg op d a) = ok v ∧
      v.val.map lnsymOpt = (aluBody (Bridge.Pvm.Instr.toLean (.TwoReg op d a))).map some := by
  obtain ⟨_, _, _, _, _, he⟩ | ⟨op', d', a', hop, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, he | he⟩ := h <;>
    simp only [Bridge.Pvm.Instr.toLean, PVM.Instr.twoReg.injEq, reduceCtorEq] at he
  obtain ⟨rfl, -, -⟩ := he
  cases op <;> simp [Bridge.Pvm.TwoRegOp.toLean, twoRegCovered] at hop <;>
  · simp [templates.alu.body, templates.alu.body2, templates.alu.movw, templates.alu.shiftv,
      templates.alu.logic, templates.alu.popcount_x13, templates.alu.add_reg, templates.alu.mul_add]
    lnsym_simp

theorem toBitVec_ofNat_val (x : Std.U64) : (UInt64.ofNat x.val).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq; simp

theorem body_twoRegImm (op : jam_pvm.instr.TwoRegImmOp) (a b : jam_pvm.instr.Reg) (x : Std.U64)
    (h : AluRows (Bridge.Pvm.Instr.toLean (.TwoRegImm op a b x))) :
    ∃ v, templates.alu.body (.TwoRegImm op a b x) = ok v ∧
      v.val.map lnsymOpt = (aluBody (Bridge.Pvm.Instr.toLean (.TwoRegImm op a b x))).map some := by
  obtain ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨op', a', b', x', hop, he⟩ | ⟨_, _, he | he⟩ := h <;>
    simp only [Bridge.Pvm.Instr.toLean, PVM.Instr.twoRegImm.injEq, reduceCtorEq] at he
  obtain ⟨rfl, -, -, -⟩ := he
  obtain ⟨h0, h1, h2, h3, e0, e1, e2, e3, hl, hm⟩ :=
    mov_const_eq (alloc.vec.Vec.new encode.Inst) (by decide) templates.alu.S1 x
  simp only [templates.alu.body, gpr_eq, bind_ok, hm]
  clear hm
  cases op <;> simp [Bridge.Pvm.TwoRegImmOp.toLean, twoRegImmCovered] at hop <;>
  · simp only [templates.alu.imm_map, bind_ok, Aeneas.Std.uncurry, Bool.false_eq_true, ↓reduceIte,
      gpr_eq]
    simp [templates.alu.body3, templates.alu.add_reg,
      templates.alu.cmp, templates.alu.movw, templates.alu.shiftv, templates.alu.logic,
      templates.alu.mul_add, templates.alu.csel, templates.alu.sext32_tail]
    simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.TwoRegImmOp.toLean, Spec.Pvm.immMap, aluBody,
      movConst, toBitVec_ofNat_val]
    lnsym_simp
    simp [e0, e1, e2, e3]

theorem body_movConst (a : jam_pvm.instr.Reg) (x : Std.U64) :
    ∃ v, templates.alu.mov_const (alloc.vec.Vec.new encode.Inst) (gprOf a) x = ok v ∧
      v.val.map lnsymOpt = (movConst (regMap (Bridge.Pvm.reg a)) (UInt64.ofNat x.val).toBitVec).map some := by
  obtain ⟨h0, h1, h2, h3, e0, e1, e2, e3, hl, hm⟩ :=
    mov_const_eq (alloc.vec.Vec.new encode.Inst) (by decide) (gprOf a) x
  refine ⟨_, hm, ?_⟩
  simp only [movConst, toBitVec_ofNat_val]
  lnsym_simp
  simp [e0, e1, e2, e3]

theorem body_regImm (op : jam_pvm.instr.RegImmOp) (a : jam_pvm.instr.Reg) (x : Std.U64)
    (h : AluRows (Bridge.Pvm.Instr.toLean (.RegImm op a x))) :
    ∃ v, templates.alu.body (.RegImm op a x) = ok v ∧
      v.val.map lnsymOpt = (aluBody (Bridge.Pvm.Instr.toLean (.RegImm op a x))).map some := by
  obtain ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, he | he⟩ := h <;>
    simp only [Bridge.Pvm.Instr.toLean, PVM.Instr.regImm.injEq, reduceCtorEq] at he
  cases op <;> simp [Bridge.Pvm.RegImmOp.toLean] at he
  simp only [templates.alu.body, gpr_eq, bind_ok, Bridge.Pvm.Instr.toLean,
    Bridge.Pvm.RegImmOp.toLean, aluBody]
  exact body_movConst a x

theorem body_regExtImm (op : jam_pvm.instr.RegExtImmOp) (a : jam_pvm.instr.Reg) (x : Std.U64) :
    ∃ v, templates.alu.body (.RegExtImm op a x) = ok v ∧
      v.val.map lnsymOpt = (aluBody (Bridge.Pvm.Instr.toLean (.RegExtImm op a x))).map some := by
  cases op
  simp only [templates.alu.body, gpr_eq, bind_ok, Bridge.Pvm.Instr.toLean,
    Bridge.Pvm.RegExtImmOp.toLean, aluBody]
  exact body_movConst a x

/-- **The Rust body is the Lean template**: for a covered row, `templates.alu.body` returns
    instructions that are all well formed and decode (via `lnsymOf`) to `aluBody`. -/
theorem body_lnsym (r : jam_pvm.instr.Instr) (h : AluRows (Bridge.Pvm.Instr.toLean r)) :
    ∃ v, templates.alu.body r = ok v ∧
      v.val.map lnsymOpt = (aluBody (Bridge.Pvm.Instr.toLean r)).map some := by
  cases r with
  | ThreeReg op a b d => exact body_threeReg op a b d h
  | TwoReg op d a => exact body_twoReg op d a h
  | TwoRegImm op a b x => exact body_twoRegImm op a b x h
  | RegImm op a x => exact body_regImm op a x h
  | RegExtImm op a x => exact body_regExtImm op a x
  | _ =>
    exfalso
    obtain ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, he | he⟩ := h <;>
      simp [Bridge.Pvm.Instr.toLean] at he

/-! ## Every covered row has a Rust preimage -/

theorem threeRegOp_toLean_ofLean (o : PVM.ThreeRegOp) :
    Bridge.Pvm.ThreeRegOp.toLean (Bridge.Pvm.ThreeRegOp.ofLean o) = o := by cases o <;> rfl
theorem twoRegOp_toLean_ofLean (o : PVM.TwoRegOp) :
    Bridge.Pvm.TwoRegOp.toLean (Bridge.Pvm.TwoRegOp.ofLean o) = o := by cases o <;> rfl
theorem twoRegImmOp_toLean_ofLean (o : PVM.TwoRegImmOp) :
    Bridge.Pvm.TwoRegImmOp.toLean (Bridge.Pvm.TwoRegImmOp.ofLean o) = o := by cases o <;> rfl
theorem reg_regOfLean (k : PVM.RegIdx) : Bridge.Pvm.reg (Bridge.Pvm.regOfLean k) = k := by
  revert k; decide
theorem imm_ofLean (x : UInt64) : UInt64.ofNat (⟨x.toBitVec⟩ : Std.U64).val = x := by
  apply UInt64.toNat_inj.mp; simp [UScalar.val]

theorem aluRows_preimage (ins : PVM.Instr) (h : AluRows ins) :
    ∃ r, Bridge.Pvm.Instr.toLean r = ins := by
  obtain ⟨op, a, b, d, -, rfl⟩ | ⟨op, d, a, -, rfl⟩ | ⟨op, a, b, x, -, rfl⟩ | ⟨a, x, rfl | rfl⟩ := h
  · exact ⟨.ThreeReg (Bridge.Pvm.ThreeRegOp.ofLean op) (Bridge.Pvm.regOfLean a)
      (Bridge.Pvm.regOfLean b) (Bridge.Pvm.regOfLean d), by
        simp [Bridge.Pvm.Instr.toLean, threeRegOp_toLean_ofLean, reg_regOfLean]⟩
  · exact ⟨.TwoReg (Bridge.Pvm.TwoRegOp.ofLean op) (Bridge.Pvm.regOfLean d)
      (Bridge.Pvm.regOfLean a), by
        simp [Bridge.Pvm.Instr.toLean, twoRegOp_toLean_ofLean, reg_regOfLean]⟩
  · exact ⟨.TwoRegImm (Bridge.Pvm.TwoRegImmOp.ofLean op) (Bridge.Pvm.regOfLean a)
      (Bridge.Pvm.regOfLean b) ⟨x.toBitVec⟩, by
        simp only [Bridge.Pvm.Instr.toLean, twoRegImmOp_toLean_ofLean, reg_regOfLean, imm_ofLean]⟩
  · exact ⟨.RegImm .LoadImm (Bridge.Pvm.regOfLean a) ⟨x.toBitVec⟩, by
      simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.RegImmOp.toLean, reg_regOfLean, imm_ofLean]⟩
  · exact ⟨.RegExtImm .LoadImm64 (Bridge.Pvm.regOfLean a) ⟨x.toBitVec⟩, by
      simp only [Bridge.Pvm.Instr.toLean, Bridge.Pvm.RegExtImmOp.toLean, reg_regOfLean, imm_ofLean]⟩

theorem rustInstr_toLean (r : jam_pvm.instr.Instr) :
    rustInstr (Bridge.Pvm.Instr.toLean r) = some r := by
  have hex : ∃ r', Bridge.Pvm.Instr.toLean r' = Bridge.Pvm.Instr.toLean r := ⟨r, rfl⟩
  rw [rustInstr, dite_cond_eq_true (eq_true hex)]
  exact congrArg some (Bridge.Pvm.Instr.toLean_injective (Classical.choose_spec hex))

/-- The dispatcher sends a covered row to the ALU group, whose `emit` is `body`. -/
theorem emit_eq_body (r : jam_pvm.instr.Instr) (cx : module.EmitCtx)
    (h : AluRows (Bridge.Pvm.Instr.toLean r)) : templates.emit r cx = templates.alu.body r := by
  unfold templates.emit templates.group
  cases r with
  | ThreeReg op a b d => simp [jam_pvm.exec_mem.is_mem_instr, templates.alu.emit]; rfl
  | TwoReg op d a => simp [jam_pvm.exec_mem.is_mem_instr, templates.alu.emit]; rfl
  | TwoRegImm op a b x =>
    obtain ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨op', a', b', x', hop, he⟩ | ⟨_, _, he | he⟩ := h <;>
      simp only [Bridge.Pvm.Instr.toLean, PVM.Instr.twoRegImm.injEq, reduceCtorEq] at he
    obtain ⟨rfl, -, -, -⟩ := he
    cases op <;> simp [Bridge.Pvm.TwoRegImmOp.toLean, twoRegImmCovered] at hop <;>
      (simp [jam_pvm.exec_mem.is_mem_instr, templates.alu.emit]; rfl)
  | RegImm op a x =>
    obtain ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, he | he⟩ := h <;>
      simp only [Bridge.Pvm.Instr.toLean, PVM.Instr.regImm.injEq, reduceCtorEq] at he
    cases op <;> simp [Bridge.Pvm.RegImmOp.toLean] at he
    simp [jam_pvm.exec_mem.is_mem_instr, templates.alu.emit]; rfl
  | RegExtImm op a x => simp [jam_pvm.exec_mem.is_mem_instr, templates.alu.emit]; rfl
  | _ =>
    exfalso
    obtain ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ | ⟨_, _, he | he⟩ := h <;>
      simp [Bridge.Pvm.Instr.toLean] at he

/-! ## The well-formed instruction list and the bytes -/

/-- An encoder instruction with its well-formedness, when it holds. -/
def wfOf (x : encode.Inst) : Option Refines.JamRecompArm64.Encode.WfInst :=
  if h : x.WF then some ⟨x, h⟩ else none

theorem filterMap_wfOf (l : List encode.Inst) (L : List ArmInst) (h : l.map lnsymOpt = L.map some) :
    (l.filterMap wfOf).map RecompArm64.Encode.lnsymOf = L ∧
      (l.filterMap wfOf).map Subtype.val = l := by
  induction l generalizing L with
  | nil => cases L <;> simp_all
  | cons x l ih =>
    cases L with
    | nil => simp at h
    | cons y L =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hx, hl⟩ := h
      unfold lnsymOpt at hx
      split at hx
      · rename_i hw
        simp only [Option.some.injEq] at hx
        obtain ⟨ih1, ih2⟩ := ih L hl
        simp [wfOf, hw, hx, ih1, ih2]
      · simp at hx

/-- The template as well-formed encoder instructions (the backend's code, for covered rows). -/
noncomputable def emitWf (c : RecompilerCore.Ctx) : List Refines.JamRecompArm64.Encode.WfInst :=
  match rustInstr c.ins with
  | some r => (okOr (templates.emit r (ctxOf c)) emptyVec).val.filterMap wfOf
  | none => []

theorem okOr_ok {α : Type} (a d : α) : okOr (ok a) d = a := by
  have h : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  rw [okOr, dite_cond_eq_true (eq_true h)]
  exact (Result.ok_injective (Classical.choose_spec h)).symm

theorem emit_facts (c : RecompilerCore.Ctx) (h : AluRows c.ins) :
    (emitWf c).map RecompArm64.Encode.lnsymOf = emitAlu c ∧
      arm64Backend.emitInstr c =
        ((emitWf c).map (fun x => Refines.JamRecompArm64.Encode.encWord x.1)).flatMap leBytes := by
  obtain ⟨r, hr⟩ := aluRows_preimage _ h
  obtain ⟨v, hv, hm⟩ := body_lnsym r (hr ▸ h)
  have he : templates.emit r (ctxOf c) = ok v := by rw [emit_eq_body r _ (hr ▸ h), hv]
  obtain ⟨h1, h2⟩ := filterMap_wfOf v.val _ hm
  have hw : emitWf c = v.val.filterMap wfOf := by
    simp [emitWf, ← hr, rustInstr_toLean, he, okOr_ok]
  refine ⟨by rw [hw, h1, emitAlu, ← hr], ?_⟩
  simp only [arm64Backend, ← hr, rustInstr_toLean, he, okOr_ok, bytesOf, hw]
  conv_lhs => rw [← h2]
  simp only [List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro x _
  obtain ⟨w, hw1, hw2⟩ := Refines.JamRecompArm64.Encode.encode_spec x.1 x.2
  simp [hw1, okOr_ok, hw2, Refines.JamRecompArm64.leBytes, leBytes]

/-- `TemplateOKAsmOn` depends on the template only on the rows it covers. -/
theorem templateOKAsmOn_congr {B : RecompilerCore.Backend} {Rows : PVM.Instr → Prop} {e e' : RecompilerCore.Ctx → List ArmInst}
    (h : TemplateOKAsmOn B Rows e) (he : ∀ c, Rows c.ins → e c = e' c) : TemplateOKAsmOn B Rows e' := by
  intro L P i c hr
  rw [← he c hr]
  exact h L P i c hr

end Recomp.Arm64.AluRust

namespace Recomp.Arm64

open Refines.JamRecompArm64 AluRust

/-- **The ARM64 backend meets the template obligation on the covered ALU rows.** The Aeneas
    translation of `templates/alu.rs` emits, for every covered row, the little-endian encodings of
    instructions that decode to `emitAlu` (`AluRust.emit_facts`); with `alu_templateOKAsm` and the
    encoder theorem `decode_encWord`, `templateOKOn_of_asm` gives `TemplateOK` on those rows. -/
theorem alu_templateOK : TemplateOKOn arm64Backend AluRows :=
  templateOKOn_of_asm RecompArm64.Encode.lnsymOf (fun x => Refines.JamRecompArm64.Encode.encWord x.1)
    RecompArm64.Encode.decode_encWord arm64Backend AluRows emitWf
    (fun c h => (emit_facts c h).2)
    (templateOKAsmOn_congr (alu_templateOKAsm arm64Backend) (fun c h => (emit_facts c h).1.symm))

end Recomp.Arm64
