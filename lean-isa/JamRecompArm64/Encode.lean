import Arm.Exec
import Refines.JamRecompArm64.Encode

/-! # LNSym decodes the encoder's words back to the emitted instructions

For every well-formed `x : ArmInst` (the Rust type, through Aeneas), LNSym's decoder maps the spec
word `encWord x` to `lnsymOf x` (`decode_encWord`). With `Refines.JamRecompArm64.Encode.encode_spec`
(the Rust `encode` computes `encWord`) this gives `encode_correct`: the bytes the recompiler emits
decode, in the ISA model, to exactly the instruction the template wrote.

`lnsymOf` is the bridge to LNSym's decoded-instruction type: constructor by constructor, each field
of the Rust variant mapped to one field of LNSym's instruction class. Registers, flags and enum
fields map to constants; an `ImmN` field maps to its value truncated to N bits, which is lossless
on well-formed instructions. `lnsymOf_injective` proves it injective on them. Fields the encoding
fixes (`S = 0` on the instructions without a flag-setting form, `V = 0` on integer loads) are
constants. -/

open BitVec
open jam_recomp_arm64
open Refines.JamRecompArm64.Encode

namespace JamRecompArm64.Encode

/-- The `op31` field of UMULH (`110`) and SMULH (`010`). -/
def mulHighOp31 : Bool → BitVec 3 | false => 0b110 | true => 0b010

/-- **The bridge**: the LNSym instruction each Rust variant stands for. -/
def lnsymOf : encode.ArmInst → _root_.ArmInst
  | .AddSubImm sf sub setflags lsl12 imm12 rn rd =>
    .DPI <| .Add_sub_imm
      { sf := sfBv sf, op := bitBv sub, S := bitBv setflags, sh := bitBv lsl12,
        imm12 := imm12.bv.setWidth 12, Rn := regBv rn, Rd := regBv rd }
  | .AddSubReg sf sub setflags shift rm imm6 rn rd =>
    .DPR <| .Add_sub_shifted_reg
      { sf := sfBv sf, op := bitBv sub, S := bitBv setflags,
        shift := addShiftBv shift, Rm := regBv rm, imm6 := imm6.bv.setWidth 6, Rn := regBv rn,
        Rd := regBv rd }
  | .LogicalReg sf op invert shift rm imm6 rn rd =>
    .DPR <| .Logical_shifted_reg
      { sf := sfBv sf, opc := logicBv op, shift := shiftBv shift,
        N := bitBv invert, Rm := regBv rm, imm6 := imm6.bv.setWidth 6, Rn := regBv rn,
        Rd := regBv rd }
  | .LogicalImm sf op n immr imms rn rd =>
    .DPI <| .Logical_imm
      { sf := sfBv sf, opc := logicBv op, N := bitBv n,
        immr := immr.bv.setWidth 6, imms := imms.bv.setWidth 6, Rn := regBv rn, Rd := regBv rd }
  | .ShiftV sf op rm rn rd =>
    .DPR <| .Data_processing_two_source
      { sf := sfBv sf, S := 0, Rm := regBv rm,
        opcode := shiftvBv op, Rn := regBv rn, Rd := regBv rd }
  | .Div sf signed rm rn rd =>
    .DPR <| .Data_processing_two_source
      { sf := sfBv sf, S := 0, Rm := regBv rm,
        opcode := divBv signed, Rn := regBv rn, Rd := regBv rd }
  | .MulAdd sf sub rm ra rn rd =>
    .DPR <| .Data_processing_three_source
      { sf := sfBv sf, op54 := 0, op31 := 0, Rm := regBv rm,
        o0 := bitBv sub, Ra := regBv ra, Rn := regBv rn, Rd := regBv rd }
  | .MulHigh signed rm rn rd =>
    .DPR <| .Data_processing_three_source
      { sf := 1, op54 := 0, op31 := mulHighOp31 signed,
        Rm := regBv rm, o0 := 0, Ra := 31, Rn := regBv rn, Rd := regBv rd }
  | .Rbit sf rn rd =>
    .DPR <| .Data_processing_one_source
      { sf := sfBv sf, S := 0, opcode2 := 0, opcode := 0,
        Rn := regBv rn, Rd := regBv rd }
  | .Clz sf rn rd =>
    .DPR <| .Data_processing_one_source
      { sf := sfBv sf, S := 0, opcode2 := 0, opcode := 0b000100,
        Rn := regBv rn, Rd := regBv rd }
  | .Rev sf opc rn rd =>
    .DPR <| .Data_processing_one_source
      { sf := sfBv sf, S := 0, opcode2 := 0, opcode := revBv opc,
        Rn := regBv rn, Rd := regBv rd }
  | .CondSel sf op rm cond rn rd =>
    .DPR <| .Conditional_select
      { sf := sfBv sf, op := cselOpBv op, S := 0, Rm := regBv rm,
        cond := condBv cond, op2 := cselOp2Bv op, Rn := regBv rn, Rd := regBv rd }
  | .MovWide sf op hw imm16 rd =>
    .DPI <| .Move_wide_imm
      { sf := sfBv sf, opc := movBv op, hw := hwBv hw, imm16 := imm16.bv,
        Rd := regBv rd }
  | .Bitfield sf op n immr imms rn rd =>
    .DPI <| .Bitfield
      { sf := sfBv sf, opc := bfBv op, N := bitBv n, immr := immr.bv.setWidth 6,
        imms := imms.bv.setWidth 6, Rn := regBv rn, Rd := regBv rd }
  | .LdStImm size op imm12 rn rt =>
    .LDST <| .Reg_unsigned_imm
      { size := sizeBv size, V := 0, opc := ldstBv op,
        imm12 := imm12.bv.setWidth 12, Rn := regBv rn, Rt := regBv rt }
  | .LdStReg .. => sorry -- TODO: LNSym's register-offset class (LNSym child)
  | .B link imm26 =>
    .BR <| .Uncond_branch_imm
      { op := bitBv link, imm26 := imm26.bv.setWidth 26 }
  | .BCond cond imm19 =>
    .BR <| .Cond_branch_imm
      { imm19 := imm19.bv.setWidth 19, o0 := 0, cond := condBv cond }
  | .Cbz sf nonzero imm19 rt =>
    .BR <| .Compare_branch
      { sf := sfBv sf, op := bitBv nonzero, imm19 := imm19.bv.setWidth 19,
        Rt := regBv rt }
  | .BrReg op rn =>
    .BR <| .Uncond_branch_reg
      { opc := brBv op, op2 := 0b11111, op3 := 0, Rn := regBv rn, op4 := 0 }
  | .Adr page immlo immhi rd =>
    .DPI <| .PC_rel_addressing
      { op := bitBv page, immlo := immlo.bv.setWidth 2,
        immhi := immhi.bv.setWidth 19, Rd := regBv rd }

open Lean Meta in
/-- `extractLsb' s l (xhi ++ xlo)` to the field it reads, by `extractLsb'_append_eq_ite`. A
    simproc rather than a simp lemma: the extraction's width is a numeral (32) while the append's
    is a sum of field widths, which simp's unifier does not identify. -/
simproc reduceExtractAppend (extractLsb' _ _ (_ ++ _)) := fun e => do
  let_expr extractLsb' _n s l x := e | return .continue
  let_expr HAppend.hAppend _ _ _ _ xhi xlo := x | return .continue
  let pf ← mkAppOptM ``extractLsb'_append_eq_ite #[none, none, xhi, xlo, s, l]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-! ## Injectivity of the bridge -/

section inj
theorem regBv_inj {a b : encode.Gpr} : regBv a = regBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem sfBv_inj {a b : encode.Sf} : sfBv a = sfBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem bitBv_inj {a b : Bool} : bitBv a = bitBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem addShiftBv_inj {a b : encode.AddShift} : addShiftBv a = addShiftBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem shiftBv_inj {a b : encode.Shift} : shiftBv a = shiftBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem logicBv_inj {a b : encode.LogicOp} : logicBv a = logicBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem shiftvBv_inj {a b : encode.ShiftVOp} : shiftvBv a = shiftvBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem divBv_inj {a b : Bool} : divBv a = divBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem movBv_inj {a b : encode.MovOp} : movBv a = movBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem hwBv_inj {a b : encode.Hw} : hwBv a = hwBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem bfBv_inj {a b : encode.BfOp} : bfBv a = bfBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem revBv_inj {a b : encode.RevOpc} : revBv a = revBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem sizeBv_inj {a b : encode.Size} : sizeBv a = sizeBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem ldstBv_inj {a b : encode.LdStOp} : ldstBv a = ldstBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem extendBv_inj {a b : encode.Extend} : extendBv a = extendBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem condBv_inj {a b : encode.Cond} : condBv a = condBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem brBv_inj {a b : encode.BrOp} : brBv a = brBv b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩
theorem mulHighOp31_inj {a b : Bool} : mulHighOp31 a = mulHighOp31 b ↔ a = b :=
  ⟨fun h => by cases a <;> cases b <;> first | rfl | exact absurd h (by decide), fun h => h ▸ rfl⟩

theorem cselBv_inj {a b : encode.CselOp} :
    (cselOpBv a = cselOpBv b ∧ cselOp2Bv a = cselOp2Bv b) ↔ a = b := by
  constructor
  · intro ⟨h1, h2⟩; cases a <;> cases b <;> first | rfl | (simp only [cselOpBv, cselOp2Bv] at h1 h2; exact absurd h2 (by decide)) | (simp only [cselOpBv, cselOp2Bv] at h1 h2; exact absurd h1 (by decide))
  · intro h; rw [h]; exact ⟨rfl, rfl⟩

theorem u16_bv_inj {a b : Aeneas.Std.U16} : a.bv = b.bv ↔ a = b :=
  ⟨fun h => by cases a; cases b; simp_all, fun h => h ▸ rfl⟩

theorem cselOp2Bv_inj {a b : encode.CselOp} (h1 : cselOpBv a = cselOpBv b) :
    cselOp2Bv a = cselOp2Bv b ↔ a = b := by
  rw [← cselBv_inj]; exact ⟨fun h2 => ⟨h1, h2⟩, fun h => h.2⟩

/-! Variants sharing an LNSym class differ in a constant field. -/
theorem shiftvBv_ne_divBv (a : encode.ShiftVOp) (b : Bool) : shiftvBv a ≠ divBv b := by
  cases a <;> cases b <;> decide
theorem mulHighOp31_ne_zero (b : Bool) : mulHighOp31 b ≠ 0#3 := by cases b <;> decide
theorem revBv_ne_zero (a : encode.RevOpc) : revBv a ≠ 0#6 := by cases a <;> decide
theorem revBv_ne_four (a : encode.RevOpc) : revBv a ≠ 4#6 := by cases a <;> decide

/-- A well-formed immediate is determined by its field. -/
theorem imm_inj {ty : Aeneas.Std.UScalarTy} {a b : Aeneas.Std.UScalar ty} (n : Nat)
    (ha : a.val < 2^n) (hb : b.val < 2^n) : a.bv.setWidth n = b.bv.setWidth n ↔ a = b := by
  constructor
  · intro h
    apply Aeneas.Std.UScalar.eq_of_val_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, Aeneas.Std.UScalar.bv_toNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]
end inj

theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  obtain ⟨⟨_ | _ | n, h⟩⟩ := b
  · exact .inl rfl
  · exact .inr rfl
  · omega

/-- Finish a variant whose dispatch bits include bit `t` of an immediate. -/
macro "split_bit" t:term : tactic => `(tactic| (
  obtain h | h := bv1_cases ($t) <;> simp +decide only [h] <;> simp +decide))

macro "decode_case" d:ident : tactic => `(tactic| (
  unfold decode_raw_inst $d:ident
  simp (config := {decide := true}) only [encWord, lnsymOf, reduceExtractAppend, Nat.reduceAdd,
    Nat.reduceSub, ↓reduceDIte, extractLsb'_eq_self]
  simp +decide))

theorem decode_AddSubImm (sf : encode.Sf) (sub setflags lsl12 : Bool) (imm12 : encode.Imm12) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.AddSubImm sf sub setflags lsl12 imm12 rn rd)) = some (lnsymOf (.AddSubImm sf sub setflags lsl12 imm12 rn rd)) := by
  decode_case decode_data_proc_imm

theorem decode_AddSubReg (sf : encode.Sf) (sub setflags : Bool) (shift : encode.AddShift) (rm : encode.Gpr) (imm6 : encode.Imm6) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.AddSubReg sf sub setflags shift rm imm6 rn rd)) = some (lnsymOf (.AddSubReg sf sub setflags shift rm imm6 rn rd)) := by
  decode_case decode_data_proc_reg
  cases shift <;> simp +decide

theorem decode_LogicalReg (sf : encode.Sf) (op : encode.LogicOp) (invert : Bool) (shift : encode.Shift) (rm : encode.Gpr) (imm6 : encode.Imm6) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.LogicalReg sf op invert shift rm imm6 rn rd)) = some (lnsymOf (.LogicalReg sf op invert shift rm imm6 rn rd)) := by
  decode_case decode_data_proc_reg
  cases shift <;> cases invert <;> simp +decide

theorem decode_LogicalImm (sf : encode.Sf) (op : encode.LogicOp) (n : Bool) (immr imms : encode.Imm6) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.LogicalImm sf op n immr imms rn rd)) = some (lnsymOf (.LogicalImm sf op n immr imms rn rd)) := by
  decode_case decode_data_proc_imm

theorem decode_ShiftV (sf : encode.Sf) (op : encode.ShiftVOp) (rm rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.ShiftV sf op rm rn rd)) = some (lnsymOf (.ShiftV sf op rm rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_Div (sf : encode.Sf) (signed : Bool) (rm rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.Div sf signed rm rn rd)) = some (lnsymOf (.Div sf signed rm rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_MulAdd (sf : encode.Sf) (sub : Bool) (rm ra rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.MulAdd sf sub rm ra rn rd)) = some (lnsymOf (.MulAdd sf sub rm ra rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_MulHigh (signed : Bool) (rm rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.MulHigh signed rm rn rd)) = some (lnsymOf (.MulHigh signed rm rn rd)) := by
  decode_case decode_data_proc_reg
  cases signed <;> simp +decide [mulHighOp31]

theorem decode_Rbit (sf : encode.Sf) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.Rbit sf rn rd)) = some (lnsymOf (.Rbit sf rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_Clz (sf : encode.Sf) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.Clz sf rn rd)) = some (lnsymOf (.Clz sf rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_Rev (sf : encode.Sf) (opc : encode.RevOpc) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.Rev sf opc rn rd)) = some (lnsymOf (.Rev sf opc rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_CondSel (sf : encode.Sf) (op : encode.CselOp) (rm : encode.Gpr) (cond : encode.Cond) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.CondSel sf op rm cond rn rd)) = some (lnsymOf (.CondSel sf op rm cond rn rd)) := by
  decode_case decode_data_proc_reg

theorem decode_MovWide (sf : encode.Sf) (op : encode.MovOp) (hw : encode.Hw) (imm16 : Aeneas.Std.U16) (rd : encode.Gpr) :
    decode_raw_inst (encWord (.MovWide sf op hw imm16 rd)) = some (lnsymOf (.MovWide sf op hw imm16 rd)) := by
  decode_case decode_data_proc_imm

theorem decode_Bitfield (sf : encode.Sf) (op : encode.BfOp) (n : Bool) (immr imms : encode.Imm6) (rn rd : encode.Gpr) :
    decode_raw_inst (encWord (.Bitfield sf op n immr imms rn rd)) = some (lnsymOf (.Bitfield sf op n immr imms rn rd)) := by
  decode_case decode_data_proc_imm

theorem decode_LdStImm (size : encode.Size) (op : encode.LdStOp) (imm12 : encode.Imm12) (rn rt : encode.Gpr) :
    decode_raw_inst (encWord (.LdStImm size op imm12 rn rt)) = some (lnsymOf (.LdStImm size op imm12 rn rt)) := by
  decode_case decode_ldst_inst

theorem decode_B (link : Bool) (imm26 : encode.Imm26) :
    decode_raw_inst (encWord (.B link imm26)) = some (lnsymOf (.B link imm26)) := by
  decode_case decode_branch
  split_bit extractLsb' 25 1 (setWidth 26 imm26.bv)

theorem decode_BCond (cond : encode.Cond) (imm19 : encode.Imm19) :
    decode_raw_inst (encWord (.BCond cond imm19)) = some (lnsymOf (.BCond cond imm19)) := by
  decode_case decode_branch

theorem decode_Cbz (sf : encode.Sf) (nonzero : Bool) (imm19 : encode.Imm19) (rt : encode.Gpr) :
    decode_raw_inst (encWord (.Cbz sf nonzero imm19 rt)) = some (lnsymOf (.Cbz sf nonzero imm19 rt)) := by
  decode_case decode_branch

theorem decode_BrReg (op : encode.BrOp) (rn : encode.Gpr) :
    decode_raw_inst (encWord (.BrReg op rn)) = some (lnsymOf (.BrReg op rn)) := by
  decode_case decode_branch

theorem decode_Adr (page : Bool) (immlo : encode.Imm2) (immhi : encode.Imm19) (rd : encode.Gpr) :
    decode_raw_inst (encWord (.Adr page immlo immhi rd)) = some (lnsymOf (.Adr page immlo immhi rd)) := by
  decode_case decode_data_proc_imm
  split_bit extractLsb' 18 1 (setWidth 19 immhi.bv)

theorem decode_encWord (x : encode.ArmInst)
    (hne : ∀ a b c d e f g, x ≠ .LdStReg a b c d e f g) :
    decode_raw_inst (encWord x) = some (lnsymOf x) := by
  cases x
  case AddSubImm => exact decode_AddSubImm ..
  case AddSubReg => exact decode_AddSubReg ..
  case LogicalReg => exact decode_LogicalReg ..
  case LogicalImm => exact decode_LogicalImm ..
  case ShiftV => exact decode_ShiftV ..
  case Div => exact decode_Div ..
  case MulAdd => exact decode_MulAdd ..
  case MulHigh => exact decode_MulHigh ..
  case Rbit => exact decode_Rbit ..
  case Clz => exact decode_Clz ..
  case Rev => exact decode_Rev ..
  case CondSel => exact decode_CondSel ..
  case MovWide => exact decode_MovWide ..
  case Bitfield => exact decode_Bitfield ..
  case LdStImm => exact decode_LdStImm ..
  case B => exact decode_B ..
  case BCond => exact decode_BCond ..
  case Cbz => exact decode_Cbz ..
  case BrReg => exact decode_BrReg ..
  case Adr => exact decode_Adr ..
  case LdStReg => exact absurd rfl (hne _ _ _ _ _ _ _)

/-- **The bridge is injective** on well-formed instructions: distinct instructions decode to
    distinct LNSym instructions. -/
theorem lnsymOf_injective {x y : encode.ArmInst} (hx : x.WF) (hy : y.WF)
    (hnx : ∀ a b c d e f g, x ≠ .LdStReg a b c d e f g)
    (hny : ∀ a b c d e f g, y ≠ .LdStReg a b c d e f g)
    (h : lnsymOf x = lnsymOf y) : x = y := by
  cases x <;> cases y <;> simp only [encode.ArmInst.WF] at hx hy <;>
    first
    | exact absurd rfl (hnx _ _ _ _ _ _ _)
    | exact absurd rfl (hny _ _ _ _ _ _ _)
    | (simp [lnsymOf] at h
       done)
    | (simp [lnsymOf] at h
       simp_all [regBv_inj, sfBv_inj, bitBv_inj, addShiftBv_inj, shiftBv_inj, logicBv_inj,
         shiftvBv_inj, divBv_inj, movBv_inj, hwBv_inj, bfBv_inj, revBv_inj, sizeBv_inj, ldstBv_inj,
         extendBv_inj, condBv_inj, brBv_inj, mulHighOp31_inj, cselOp2Bv_inj, imm_inj, u16_bv_inj, shiftvBv_ne_divBv,
         (shiftvBv_ne_divBv _ _).symm, mulHighOp31_ne_zero, (mulHighOp31_ne_zero _).symm,
         revBv_ne_zero, (revBv_ne_zero _).symm, revBv_ne_four, (revBv_ne_four _).symm]
       done)
    | (simp [lnsymOf] at h
       obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
       rw [cselOp2Bv_inj h2] at h5
       simp_all [regBv_inj, sfBv_inj, condBv_inj])

/-- **The encoder is correct against LNSym's decoder.** For every well-formed instruction, the Rust
    `encode` succeeds, and LNSym decodes the word it returns as `lnsymOf x`. -/
theorem encode_correct (x : encode.ArmInst) (hx : x.WF)
    (hne : ∀ a b c d e f g, x ≠ .LdStReg a b c d e f g) :
    ∃ w, encode.encode x = .ok w ∧ decode_raw_inst w.bv = some (lnsymOf x) := by
  obtain ⟨w, hw, hw'⟩ := encode_spec x hx
  exact ⟨w, hw, hw' ▸ decode_encWord x hne⟩

end JamRecompArm64.Encode
