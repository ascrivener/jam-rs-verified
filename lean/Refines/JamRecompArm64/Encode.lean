import Generated.JamRecompArm64.Funs

/-! # The ARM64 encoder (`crates/jam-recomp-arm64/src/encode.rs`)

The Rust `encode` places each field of an `ArmInst` at its bit position with shifts and `|`. This
file states the instruction word as a Lean spec, `encWord`: a concatenation of the fields, most
significant first, in the layout of the Arm ARM's encoding tables (chapter C4). It proves the Rust
equal to that spec for every well-formed instruction (`encode_spec`), and the little-endian byte
order of `encode_le` (`encode_le_spec`).

This file is ISA-model-free. That `encWord x` is the instruction LNSym decodes as `lnsymOf x` is
proved in `lean-isa/JamRecompArm64/Encode.lean`.

`ArmInst.WF`: every `ImmN` field holds a value below 2^N. The checked constructors establish it
(`Imm12.new_spec` etc., and the offset helpers). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamRecompArm64.Encode

open jam_recomp_arm64

/-! ## Field encodings (constructor to constant) -/

def regBv : encode.Gpr → BitVec 5
  | .X0 => 0 | .X1 => 1 | .X2 => 2 | .X3 => 3 | .X4 => 4 | .X5 => 5 | .X6 => 6 | .X7 => 7
  | .X8 => 8 | .X9 => 9 | .X10 => 10 | .X11 => 11 | .X12 => 12 | .X13 => 13 | .X14 => 14
  | .X15 => 15 | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19 | .X20 => 20 | .X21 => 21
  | .X22 => 22 | .X23 => 23 | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27 | .X28 => 28
  | .X29 => 29 | .X30 => 30 | .R31 => 31

def bitBv : Bool → BitVec 1 | false => 0 | true => 1
def sfBv : encode.Sf → BitVec 1 | .W => 0 | .X => 1
def addShiftBv : encode.AddShift → BitVec 2 | .Lsl => 0 | .Lsr => 1 | .Asr => 2
def shiftBv : encode.Shift → BitVec 2 | .Lsl => 0 | .Lsr => 1 | .Asr => 2 | .Ror => 3
def logicBv : encode.LogicOp → BitVec 2 | .And => 0 | .Orr => 1 | .Eor => 2 | .Ands => 3
def shiftvBv : encode.ShiftVOp → BitVec 6
  | .Lslv => 0b001000 | .Lsrv => 0b001001 | .Asrv => 0b001010 | .Rorv => 0b001011
def divBv : Bool → BitVec 6 | false => 0b000010 | true => 0b000011
def cselOpBv : encode.CselOp → BitVec 1 | .Csel => 0 | .Csinc => 0 | .Csinv => 1 | .Csneg => 1
def cselOp2Bv : encode.CselOp → BitVec 2 | .Csel => 0 | .Csinc => 1 | .Csinv => 0 | .Csneg => 1
def movBv : encode.MovOp → BitVec 2 | .Movn => 0b00 | .Movz => 0b10 | .Movk => 0b11
def hwBv : encode.Hw → BitVec 2 | .H0 => 0 | .H1 => 1 | .H2 => 2 | .H3 => 3
def bfBv : encode.BfOp → BitVec 2 | .Sbfm => 0b00 | .Ubfm => 0b10
def revBv : encode.RevOpc → BitVec 6 | .Rev16 => 0b000001 | .Rev32 => 0b000010 | .Rev64 => 0b000011
def sizeBv : encode.Size → BitVec 2 | .B => 0 | .H => 1 | .W => 2 | .X => 3
def ldstBv : encode.LdStOp → BitVec 2 | .Str => 0b00 | .Ldr => 0b01 | .Ldrs => 0b10
def extendBv : encode.Extend → BitVec 3 | .Uxtw => 0b010 | .Lsl => 0b011 | .Sxtw => 0b110 | .Sxtx => 0b111
def condBv : encode.Cond → BitVec 4
  | .Eq => 0 | .Ne => 1 | .Hs => 2 | .Lo => 3 | .Mi => 4 | .Pl => 5 | .Vs => 6 | .Vc => 7
  | .Hi => 8 | .Ls => 9 | .Ge => 10 | .Lt => 11 | .Gt => 12 | .Le => 13 | .Al => 14 | .Nv => 15
def brBv : encode.BrOp → BitVec 4 | .Br => 0b0000 | .Ret => 0b0010

/-! ## Well-formedness and the spec word -/

/-- Every `ImmN` field holds a value below 2^N. -/
def _root_.jam_recomp_arm64.encode.ArmInst.WF : encode.ArmInst → Prop
  | .AddSubImm _ _ _ _ imm12 _ _ => imm12.val < 2^12
  | .AddSubReg _ _ _ _ _ imm6 _ _ => imm6.val < 2^6
  | .LogicalReg _ _ _ _ _ imm6 _ _ => imm6.val < 2^6
  | .LogicalImm _ _ _ immr imms _ _ => immr.val < 2^6 ∧ imms.val < 2^6
  | .ShiftV .. | .Div .. | .MulAdd .. | .MulHigh .. | .Rbit .. | .Clz .. | .Rev .. => True
  | .CondSel .. | .MovWide .. | .LdStReg .. | .BrReg .. => True
  | .Bitfield _ _ _ immr imms _ _ => immr.val < 2^6 ∧ imms.val < 2^6
  | .LdStImm _ _ imm12 _ _ => imm12.val < 2^12
  | .B _ imm26 => imm26.val < 2^26
  | .BCond _ imm19 => imm19.val < 2^19
  | .Cbz _ _ imm19 _ => imm19.val < 2^19
  | .Adr _ immlo immhi _ => immlo.val < 2^2 ∧ immhi.val < 2^19

/-- The instruction word, field by field from bit 31 down (Arm ARM C4). Zero fields stand for bits
    the encoding fixes at 0. -/
def encWord : encode.ArmInst → BitVec 32
  | .AddSubImm sf sub setflags lsl12 imm12 rn rd =>
    sfBv sf ++ bitBv sub ++ bitBv setflags ++ 0b100010#6 ++ bitBv lsl12 ++ imm12.bv.setWidth 12 ++
      regBv rn ++ regBv rd
  | .AddSubReg sf sub setflags shift rm imm6 rn rd =>
    sfBv sf ++ bitBv sub ++ bitBv setflags ++ 0b01011#5 ++ addShiftBv shift ++ 0#1 ++ regBv rm ++
      imm6.bv.setWidth 6 ++ regBv rn ++ regBv rd
  | .LogicalReg sf op invert shift rm imm6 rn rd =>
    sfBv sf ++ logicBv op ++ 0b01010#5 ++ shiftBv shift ++ bitBv invert ++ regBv rm ++
      imm6.bv.setWidth 6 ++ regBv rn ++ regBv rd
  | .LogicalImm sf op n immr imms rn rd =>
    sfBv sf ++ logicBv op ++ 0b100100#6 ++ bitBv n ++ immr.bv.setWidth 6 ++ imms.bv.setWidth 6 ++
      regBv rn ++ regBv rd
  | .ShiftV sf op rm rn rd =>
    sfBv sf ++ 0#2 ++ 0b11010110#8 ++ regBv rm ++ shiftvBv op ++ regBv rn ++ regBv rd
  | .Div sf signed rm rn rd =>
    sfBv sf ++ 0#2 ++ 0b11010110#8 ++ regBv rm ++ divBv signed ++ regBv rn ++ regBv rd
  | .MulAdd sf sub rm ra rn rd =>
    sfBv sf ++ 0#2 ++ 0b11011#5 ++ 0#3 ++ regBv rm ++ bitBv sub ++ regBv ra ++ regBv rn ++ regBv rd
  | .MulHigh signed rm rn rd =>
    1#1 ++ 0#2 ++ 0b11011#5 ++ bitBv (!signed) ++ 0b10#2 ++ regBv rm ++ 0#1 ++ 0b11111#5 ++
      regBv rn ++ regBv rd
  | .Rbit sf rn rd =>
    sfBv sf ++ 1#1 ++ 0#1 ++ 0b11010110#8 ++ 0#5 ++ 0#6 ++ regBv rn ++ regBv rd
  | .Clz sf rn rd =>
    sfBv sf ++ 1#1 ++ 0#1 ++ 0b11010110#8 ++ 0#5 ++ 0b000100#6 ++ regBv rn ++ regBv rd
  | .Rev sf opc rn rd =>
    sfBv sf ++ 1#1 ++ 0#1 ++ 0b11010110#8 ++ 0#5 ++ revBv opc ++ regBv rn ++ regBv rd
  | .CondSel sf op rm cond rn rd =>
    sfBv sf ++ cselOpBv op ++ 0#1 ++ 0b11010100#8 ++ regBv rm ++ condBv cond ++ cselOp2Bv op ++
      regBv rn ++ regBv rd
  | .MovWide sf op hw imm16 rd =>
    sfBv sf ++ movBv op ++ 0b100101#6 ++ hwBv hw ++ imm16.bv ++ regBv rd
  | .Bitfield sf op n immr imms rn rd =>
    sfBv sf ++ bfBv op ++ 0b100110#6 ++ bitBv n ++ immr.bv.setWidth 6 ++ imms.bv.setWidth 6 ++
      regBv rn ++ regBv rd
  | .LdStImm size op imm12 rn rt =>
    sizeBv size ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ ldstBv op ++ imm12.bv.setWidth 12 ++ regBv rn ++
      regBv rt
  | .LdStReg size op rm ext scaled rn rt =>
    sizeBv size ++ 0b111#3 ++ 0#1 ++ 0#2 ++ ldstBv op ++ 1#1 ++ regBv rm ++ extendBv ext ++
      bitBv scaled ++ 0b10#2 ++ regBv rn ++ regBv rt
  | .B link imm26 => bitBv link ++ 0b00101#5 ++ imm26.bv.setWidth 26
  | .BCond cond imm19 => 0b01010100#8 ++ imm19.bv.setWidth 19 ++ 0#1 ++ condBv cond
  | .Cbz sf nonzero imm19 rt =>
    sfBv sf ++ 0b011010#6 ++ bitBv nonzero ++ imm19.bv.setWidth 19 ++ regBv rt
  | .BrReg op rn => 0b1101011#7 ++ brBv op ++ 0b11111#5 ++ 0#6 ++ regBv rn ++ 0#5
  | .Adr page immlo immhi rd =>
    bitBv page ++ immlo.bv.setWidth 2 ++ 0b10000#5 ++ immhi.bv.setWidth 19 ++ regBv rd

/-! ## The Rust helpers -/

section helpers
local macro "helper" : tactic => `(tactic| (cases ‹_› <;> rfl))

theorem reg_bits_eq (r : encode.Gpr) :
    encode.reg_bits r = ok ⟨(regBv r).setWidth 32⟩ := by helper
theorem bit_eq (b : Bool) : encode.bit b = ok ⟨(bitBv b).setWidth 32⟩ := by helper
theorem sf_bits_eq (a : encode.Sf) :
    encode.sf_bits a = ok ⟨(sfBv a).setWidth 32⟩ := by helper
theorem add_shift_bits_eq (a : encode.AddShift) :
    encode.add_shift_bits a = ok ⟨(addShiftBv a).setWidth 32⟩ := by helper
theorem shift_bits_eq (a : encode.Shift) :
    encode.shift_bits a = ok ⟨(shiftBv a).setWidth 32⟩ := by helper
theorem logic_bits_eq (a : encode.LogicOp) :
    encode.logic_bits a = ok ⟨(logicBv a).setWidth 32⟩ := by helper
theorem shiftv_bits_eq (a : encode.ShiftVOp) :
    encode.shiftv_bits a = ok ⟨(shiftvBv a).setWidth 32⟩ := by helper
theorem div_bits_eq (a : Bool) :
    encode.div_bits a = ok ⟨(divBv a).setWidth 32⟩ := by helper
theorem csel_op_bit_eq (a : encode.CselOp) :
    encode.csel_op_bit a = ok ⟨(cselOpBv a).setWidth 32⟩ := by helper
theorem csel_op2_bits_eq (a : encode.CselOp) :
    encode.csel_op2_bits a = ok ⟨(cselOp2Bv a).setWidth 32⟩ := by helper
theorem mov_bits_eq (a : encode.MovOp) :
    encode.mov_bits a = ok ⟨(movBv a).setWidth 32⟩ := by helper
theorem hw_bits_eq (a : encode.Hw) :
    encode.hw_bits a = ok ⟨(hwBv a).setWidth 32⟩ := by helper
theorem bf_bits_eq (a : encode.BfOp) :
    encode.bf_bits a = ok ⟨(bfBv a).setWidth 32⟩ := by helper
theorem rev_bits_eq (a : encode.RevOpc) :
    encode.rev_bits a = ok ⟨(revBv a).setWidth 32⟩ := by helper
theorem size_bits_eq (a : encode.Size) :
    encode.size_bits a = ok ⟨(sizeBv a).setWidth 32⟩ := by helper
theorem ldst_bits_eq (a : encode.LdStOp) :
    encode.ldst_bits a = ok ⟨(ldstBv a).setWidth 32⟩ := by helper
theorem extend_bits_eq (a : encode.Extend) :
    encode.extend_bits a = ok ⟨(extendBv a).setWidth 32⟩ := by helper
theorem cond_bits_eq (a : encode.Cond) :
    encode.cond_bits a = ok ⟨(condBv a).setWidth 32⟩ := by helper
theorem br_bits_eq (a : encode.BrOp) :
    encode.br_bits a = ok ⟨(brBv a).setWidth 32⟩ := by helper
end helpers

/-- A left shift of a `u32` by an in-range `i32` literal. -/
theorem shl_spec (x : Std.U32) (y : Std.I32) (h0 : 0 ≤ y.val) (h : y.val < 32) :
    x <<< y = ok ⟨x.bv <<< y.toNat⟩ := by
  have h1 : y.toNat < 32 := by scalar_tac
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0]
  simp [UScalarTy.numBits, h1]

theorem cast32_bv {ty : UScalarTy} (x : UScalar ty) :
    (UScalar.cast .U32 x).bv = x.bv.setWidth 32 := rfl

/-- Truncating a field to its width and widening it again changes nothing when it fits. -/
theorem setWidth_setWidth_of_lt {w : Nat} (x : BitVec w) (n : Nat) (h : x.toNat < 2^n) :
    (x.setWidth n).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt h]

/-- The helper equations and the shift rule, for unfolding `encode`. -/
local macro "encode_unfold" : tactic => `(tactic| (
  simp (disch := first | decide | scalar_tac) only [encode.encode, reg_bits_eq, bit_eq, sf_bits_eq,
    add_shift_bits_eq, shift_bits_eq, logic_bits_eq, shiftv_bits_eq, div_bits_eq, csel_op_bit_eq,
    csel_op2_bits_eq, mov_bits_eq, hw_bits_eq, bf_bits_eq, rev_bits_eq, size_bits_eq, ldst_bits_eq,
    extend_bits_eq, cond_bits_eq, br_bits_eq, encode.Imm2.get, encode.Imm6.get, encode.Imm12.get,
    encode.Imm19.get, encode.Imm26.get, lift, bind_ok, shl_spec]))

/-- The rest of one variant: rewrite the spec concatenation into the Rust's `|||` of shifted
    fields, then normalise both sides. -/
local macro "encode_close" : tactic => `(tactic| (
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.bv_or, encWord]
  refine Eq.trans ?_ (BitVec.setWidth_eq _)
  repeat rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simp only [BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, Nat.reduceAdd]
  try simp (disch := first | decide | (simp only [UScalar.bv_toNat]; omega)) only
    [setWidth_setWidth_of_lt]
  simp [cast32_bv]))

set_option maxRecDepth 8192 in
/-- **The encoder computes the spec word.** For every well-formed instruction `x`, the Rust
    `encode(&x)` succeeds with the 32-bit word `encWord x`. -/
theorem encode_spec (x : encode.ArmInst) (hx : x.WF) :
    ∃ w, encode.encode x = ok w ∧ w.bv = encWord x := by
  cases x <;> simp only [encode.ArmInst.WF] at hx <;> encode_unfold
  case AddSubImm => encode_close
  case AddSubReg => encode_close
  case LogicalReg => encode_close
  case LogicalImm => encode_close
  case ShiftV => encode_close
  case Div => encode_close
  case MulAdd => encode_close
  case MulHigh => encode_close
  case Rbit => encode_close
  case Clz => encode_close
  case Rev => encode_close
  case CondSel => encode_close
  case MovWide => encode_close
  case Bitfield => encode_close
  case LdStImm => encode_close
  case LdStReg => encode_close
  case B => encode_close
  case BCond => encode_close
  case Cbz => encode_close
  case BrReg => encode_close
  case Adr => encode_close

/-- A logical right shift of a `u32` by an in-range `i32` literal. -/
theorem shr_spec (x : Std.U32) (y : Std.I32) (h0 : 0 ≤ y.val) (h : y.val < 32) :
    x >>> y = ok ⟨x.bv >>> y.toNat⟩ := by
  have h1 : y.toNat < 32 := by scalar_tac
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight, h0]
  simp [UScalarTy.numBits, h1]

/-- One byte of a word: `(w >>> k) &&& 0xff`, truncated to 8 bits, is bits `k .. k+7`. -/
theorem byte_bv (w : BitVec 32) (k : Nat) :
    ((w >>> k) &&& 255#32).setWidth 8 = w.extractLsb' k 8 := by
  apply BitVec.eq_of_getElem_eq; intro j hj
  simp only [BitVec.getElem_setWidth, BitVec.getElem_extractLsb', BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight]
  have : (255#32).getLsbD j = true := by
    obtain _|_|_|_|_|_|_|_|j := j <;> first | rfl | omega
  simp [this]

/-- **The code bytes are the spec word, little-endian.** -/
theorem encode_le_spec (x : encode.ArmInst) (hx : x.WF) :
    ∃ a, encode.encode_le x = ok a ∧
      a.val.map (·.bv) = [(encWord x).extractLsb' 0 8, (encWord x).extractLsb' 8 8,
        (encWord x).extractLsb' 16 8, (encWord x).extractLsb' 24 8] := by
  obtain ⟨w, hw, hw'⟩ := encode_spec x hx
  simp (disch := first | decide | scalar_tac) only [encode.encode_le, hw, bind_ok, lift, shr_spec]
  refine ⟨_, rfl, ?_⟩
  simp only [Array.make, ← hw']
  show List.map (fun x : Std.U8 => x.bv) [_, _, _, _] = _
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  have hb : ∀ k : Nat, (UScalar.cast .U8 ((⟨w.bv >>> k⟩ : Std.U32) &&& 255#u32)).bv =
      w.bv.extractLsb' k 8 := fun k => byte_bv w.bv k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hb 0; simp only [BitVec.ushiftRight_zero] at this; exact this
  · exact hb 8
  · exact hb 16
  · exact hb 24

/-! ## The checked constructors establish the field bounds -/

section new
local macro "new_spec" : tactic => `(tactic| (
  simp only [encode.Imm2.new, encode.Imm6.new, encode.Imm12.new, encode.Imm19.new,
    encode.Imm26.new, lift, bind_ok]
  split
  · refine ⟨_, rfl, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h
      try simp only [UScalar.cast_val_eq]
      constructor <;> scalar_tac
    · congr 1
      apply UScalar.eq_of_val_eq
      try simp only [UScalar.cast_val_eq]
      scalar_tac
  · refine ⟨_, rfl, fun i => ⟨fun h => (nomatch h), fun h => ?_⟩⟩
    scalar_tac))

/-- `Imm2::new(v)` is `Some i` exactly when `v < 2^2`, and then `i` holds `v`. -/
theorem Imm2_new_spec (v : Std.U32) : ∃ r, encode.Imm2.new v = ok r ∧
    ∀ i : encode.Imm2, r = some i ↔ v.val < 2^2 ∧ i.val = v.val := by new_spec
/-- `Imm6::new(v)` is `Some i` exactly when `v < 2^6`, and then `i` holds `v`. -/
theorem Imm6_new_spec (v : Std.U32) : ∃ r, encode.Imm6.new v = ok r ∧
    ∀ i : encode.Imm6, r = some i ↔ v.val < 2^6 ∧ i.val = v.val := by new_spec
/-- `Imm12::new(v)` is `Some i` exactly when `v < 2^12`, and then `i` holds `v`. -/
theorem Imm12_new_spec (v : Std.U32) : ∃ r, encode.Imm12.new v = ok r ∧
    ∀ i : encode.Imm12, r = some i ↔ v.val < 2^12 ∧ i.val = v.val := by new_spec
/-- `Imm19::new(v)` is `Some i` exactly when `v < 2^19`, and then `i` holds `v`. -/
theorem Imm19_new_spec (v : Std.U32) : ∃ r, encode.Imm19.new v = ok r ∧
    ∀ i : encode.Imm19, r = some i ↔ v.val < 2^19 ∧ i.val = v.val := by new_spec
/-- `Imm26::new(v)` is `Some i` exactly when `v < 2^26`, and then `i` holds `v`. -/
theorem Imm26_new_spec (v : Std.U32) : ∃ r, encode.Imm26.new v = ok r ∧
    ∀ i : encode.Imm26, r = some i ↔ v.val < 2^26 ∧ i.val = v.val := by new_spec
end new

end Refines.JamRecompArm64.Encode
