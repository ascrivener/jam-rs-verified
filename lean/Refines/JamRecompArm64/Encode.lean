import Generated.JamRecompArm64.Funs

/-! # The ARM64 encoder (`crates/jam-recomp-arm64/src/encode.rs`)

The Rust `encode` places each field of an `Inst` at its bit position with shifts and `|`. This
file states the instruction word as a Lean spec, `encWord`: a concatenation of the fields, most
significant first, in the layout of the Arm ARM's encoding tables (chapter C4). It proves the Rust
equal to that spec for every well-formed instruction (`encode_spec`), and the little-endian byte
order of `encode_le` (`encode_le_spec`).

This file is ISA-model-free. That `encWord x` is the instruction LNSym decodes as `lnsymOf x` is
proved in `lean-isa/JamRecompArm64/Encode.lean`.

`Inst.WF`: every `ImmN` field holds a value below 2^N. The checked constructors establish it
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
def _root_.jam_recomp_arm64.encode.Inst.WF : encode.Inst → Prop
  | .AddSubImm _ _ _ _ imm12 _ _ => imm12.val < 2^12
  | .AddSubReg _ _ _ _ _ imm6 _ _ => imm6.val < 2^6
  | .LogicalReg _ _ _ _ _ imm6 _ _ => imm6.val < 2^6
  | .LogicalImm _ _ _ immr imms _ _ => immr.val < 2^6 ∧ imms.val < 2^6
  | .ShiftV .. | .Div .. | .MulAdd .. | .MulHigh .. | .Rbit .. | .Clz .. | .Rev .. => True
  | .CondSel .. | .MovWide .. | .LdStReg .. | .BrReg .. | .Nop => True
  | .Bitfield _ _ _ immr imms _ _ => immr.val < 2^6 ∧ imms.val < 2^6
  | .Extr _ _ _ imms _ _ => imms.val < 2^6
  | .LdStImm _ _ imm12 _ _ => imm12.val < 2^12
  | .B _ imm26 => imm26.val < 2^26
  | .BCond _ imm19 => imm19.val < 2^19
  | .Cbz _ _ imm19 _ => imm19.val < 2^19
  | .Adr _ immlo immhi _ => immlo.val < 2^2 ∧ immhi.val < 2^19

instance : DecidablePred encode.Inst.WF := fun x => by
  cases x <;> unfold encode.Inst.WF <;> infer_instance

/-- The well-formed instructions: the subset type of the encoder theorems. -/
abbrev WfInst := {x : encode.Inst // x.WF}

/-- The instruction word, field by field from bit 31 down (Arm ARM C4). Zero fields stand for bits
    the encoding fixes at 0. -/
def encWord : encode.Inst → BitVec 32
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
  | .Extr sf n rm imms rn rd =>
    sfBv sf ++ 0#2 ++ 0b100111#6 ++ bitBv n ++ 0#1 ++ regBv rm ++ imms.bv.setWidth 6 ++ regBv rn ++
      regBv rd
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
  | .Nop => 0b11010101000000110010#20 ++ 0#4 ++ 0#3 ++ 0b11111#5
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
theorem encode_spec (x : encode.Inst) (hx : x.WF) :
    ∃ w, encode.encode x = ok w ∧ w.bv = encWord x := by
  cases x <;> simp only [encode.Inst.WF] at hx <;> encode_unfold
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
  case Extr => encode_close
  case LdStImm => encode_close
  case LdStReg => encode_close
  case B => encode_close
  case BCond => encode_close
  case Cbz => encode_close
  case BrReg => encode_close
  case Nop => encode_close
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

/-- `encode` never fails, whatever the fields hold: every shift amount is a constant below 32.
    (Without `WF` the word may mix fields, which `encode_spec` excludes.) -/
theorem _root_.Refines.JamRecompArm64.encode_ok (x : encode.Inst) : ∃ w, encode.encode x = ok w := by
  cases x <;> encode_unfold <;> exact ⟨_, rfl⟩

/-- **The code bytes are the spec word, little-endian.** -/
theorem encode_le_spec (x : encode.Inst) (hx : x.WF) :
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

/-! `WF` from the checked constructors: a field built by `ImmN::new` fits its width. -/
theorem Imm2_new_lt {v : Std.U32} {i : encode.Imm2} (h : encode.Imm2.new v = ok (some i)) :
    i.val < 2^2 := by
  obtain ⟨r, hr, hi⟩ := Imm2_new_spec v; rw [h] at hr; have e := Result.ok_injective hr; subst e; exact ((hi i).1 rfl).2 ▸ ((hi i).1 rfl).1
theorem Imm6_new_lt {v : Std.U32} {i : encode.Imm6} (h : encode.Imm6.new v = ok (some i)) :
    i.val < 2^6 := by
  obtain ⟨r, hr, hi⟩ := Imm6_new_spec v; rw [h] at hr; have e := Result.ok_injective hr; subst e; exact ((hi i).1 rfl).2 ▸ ((hi i).1 rfl).1
theorem Imm12_new_lt {v : Std.U32} {i : encode.Imm12} (h : encode.Imm12.new v = ok (some i)) :
    i.val < 2^12 := by
  obtain ⟨r, hr, hi⟩ := Imm12_new_spec v; rw [h] at hr; have e := Result.ok_injective hr; subst e; exact ((hi i).1 rfl).2 ▸ ((hi i).1 rfl).1
theorem Imm19_new_lt {v : Std.U32} {i : encode.Imm19} (h : encode.Imm19.new v = ok (some i)) :
    i.val < 2^19 := by
  obtain ⟨r, hr, hi⟩ := Imm19_new_spec v; rw [h] at hr; have e := Result.ok_injective hr; subst e; exact ((hi i).1 rfl).2 ▸ ((hi i).1 rfl).1
theorem Imm26_new_lt {v : Std.U32} {i : encode.Imm26} (h : encode.Imm26.new v = ok (some i)) :
    i.val < 2^26 := by
  obtain ⟨r, hr, hi⟩ := Imm26_new_spec v; rw [h] at hr; have e := Result.ok_injective hr; subst e; exact ((hi i).1 rfl).2 ▸ ((hi i).1 rfl).1

/-! Literal fields: `ImmN::lit v` returns `v` when it fits, and `ImmN::ZERO` is 0. -/
theorem Imm2_lit_spec (v : encode.Imm2) (h : v.val < 2^2) : encode.Imm2.lit v = ok v := by
  unfold encode.Imm2.lit
  simp only [massert, show v < 4#u8 from by scalar_tac, reduceIte, bind_ok]
theorem Imm2_zero_val : (encode.Imm2.ZERO).val = 0 := by
  unfold encode.Imm2.ZERO; rfl
theorem Imm6_lit_spec (v : encode.Imm6) (h : v.val < 2^6) : encode.Imm6.lit v = ok v := by
  unfold encode.Imm6.lit
  simp only [massert, show v < 64#u8 from by scalar_tac, reduceIte, bind_ok]
theorem Imm6_zero_val : (encode.Imm6.ZERO).val = 0 := by
  unfold encode.Imm6.ZERO; rfl
theorem Imm12_lit_spec (v : encode.Imm12) (h : v.val < 2^12) : encode.Imm12.lit v = ok v := by
  unfold encode.Imm12.lit
  simp only [massert, show v < 4096#u16 from by scalar_tac, reduceIte, bind_ok]
theorem Imm12_zero_val : (encode.Imm12.ZERO).val = 0 := by
  unfold encode.Imm12.ZERO; rfl
theorem Imm19_lit_spec (v : encode.Imm19) (h : v.val < 2^19) : encode.Imm19.lit v = ok v := by
  unfold encode.Imm19.lit
  simp only [massert, show v < 524288#u32 from by scalar_tac, reduceIte, bind_ok]
theorem Imm19_zero_val : (encode.Imm19.ZERO).val = 0 := by
  unfold encode.Imm19.ZERO; rfl
theorem Imm26_lit_spec (v : encode.Imm26) (h : v.val < 2^26) : encode.Imm26.lit v = ok v := by
  unfold encode.Imm26.lit
  simp only [massert, show v < 67108864#u32 from by scalar_tac, reduceIte, bind_ok]
theorem Imm26_zero_val : (encode.Imm26.ZERO).val = 0 := by
  unfold encode.Imm26.ZERO; rfl
end new

/-! ## The branch-offset helpers

The fields the offset helpers return reproduce the target in LNSym's address arithmetic: a branch
at `f` with field `imm` goes to `f + signExtend 64 (imm : 00)`, and ADRP at `f` followed by
ADD #lo12 computes `(f with its low 12 bits cleared) + signExtend 64 (immhi : immlo : 0¹²) + lo12`.
The range conditions are stated as the Rust tests them, on `d = to - from` (mod 2^64). -/

section offsets
open BitVec
set_option linter.unusedSimpArgs false

/-- A sign-extended word offset reproduces `d` when `d` is a multiple of 4 in [-2^27, 2^27). -/
theorem sext26 (d : BitVec 64) (h4 : d.toNat % 4 = 0) (hr : (d.toNat + 2^27) % 2^64 < 2^28) :
    signExtend 64 ((d >>> 2).setWidth 26 ++ 0#2) = d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hd := d.isLt
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.zero_mod, Nat.or_zero]
  split <;> simp_all <;> omega

/-- As `sext26`, for 19-bit fields: `d` a multiple of 4 in [-2^20, 2^20). -/
theorem sext19 (d : BitVec 64) (h4 : d.toNat % 4 = 0) (hr : (d.toNat + 2^20) % 2^64 < 2^21) :
    signExtend 64 ((d >>> 2).setWidth 19 ++ 0#2) = d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hd := d.isLt
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.zero_mod, Nat.or_zero]
  split <;> simp_all <;> omega

theorem shr64_spec (x : Std.U64) (y : Std.I32) (h0 : 0 ≤ y.val) (h : y.val < 64) :
    x >>> y = ok ⟨x.bv >>> y.toNat⟩ := by
  have h1 : y.toNat < 64 := by scalar_tac
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight, h0]
  simp [UScalarTy.numBits, h1]
theorem shl64_spec (x : Std.U64) (y : Std.I32) (h0 : 0 ≤ y.val) (h : y.val < 64) :
    x <<< y = ok ⟨x.bv <<< y.toNat⟩ := by
  have h1 : y.toNat < 64 := by scalar_tac
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0]
  simp [UScalarTy.numBits, h1]

theorem val_mk64 (b : BitVec 64) : (⟨b⟩ : Std.U64).val = b.toNat := rfl

theorem cast_mask26 (x : BitVec 64) :
    (UScalar.cast .U32 ((⟨x⟩ : Std.U64) &&& 67108863#u64)).val < 2^26 ∧
    (UScalar.cast .U32 ((⟨x⟩ : Std.U64) &&& 67108863#u64)).bv.setWidth 26 = x.setWidth 26 := by
  have hv : (UScalar.cast .U32 ((⟨x⟩ : Std.U64) &&& 67108863#u64)).val = x.toNat % 2^26 := by
    show (x.toNat &&& 67108863) % 2^32 = _
    rw [show (67108863 : Nat) = 2^26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UScalar.bv_toNat, hv]
  omega

theorem cast_mask19 (x : BitVec 64) :
    (UScalar.cast .U32 ((⟨x⟩ : Std.U64) &&& 524287#u64)).val < 2^19 ∧
    (UScalar.cast .U32 ((⟨x⟩ : Std.U64) &&& 524287#u64)).bv.setWidth 19 = x.setWidth 19 := by
  have hv : (UScalar.cast .U32 ((⟨x⟩ : Std.U64) &&& 524287#u64)).val = x.toNat % 2^19 := by
    show (x.toNat &&& 524287) % 2^32 = _
    rw [show (524287 : Nat) = 2^19 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UScalar.bv_toNat, hv]
  omega

/-- **`imm26_offset(from, to)`** (B/BL) is `Some` exactly when `to - from` is a multiple of 4
    in [-2^27, 2^27), and then its field is well formed and branches from `from` to `to`. -/
theorem imm26_offset_spec (f t : Std.U64) : ∃ r, encode.imm26_offset f t = ok r ∧
    (r.isSome ↔ (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2^27) % 2^64 < 2^28) ∧
    ∀ i, r = some i → i.val < 2^26 ∧ f.bv + signExtend 64 (i.bv.setWidth 26 ++ 0#2) = t.bv := by
  simp (disch := first | decide | scalar_tac) only [encode.imm26_offset, lift, bind_ok, shr64_spec, shl64_spec]
  have e3 : (3 : Nat) = 2^2 - 1 := rfl
  have ht := t.hBounds; have hf := f.hBounds
  split <;> rename_i h1 <;> simp [UScalar.eq_equiv_bv_eq, BitVec.toNat_eq] at h1 <;>
    rw [e3, Nat.and_two_pow_sub_one_eq_mod] at h1
  · split <;> rename_i h2 <;> simp [UScalar.lt_equiv, U64.size] at h2 <;>
      simp [UScalarTy.numBits, U64.numBits, val_mk64] at h2 ht hf
    · refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Option.isSome_some, true_iff, BitVec.toNat_sub, UScalar.bv_toNat]
        simp [UScalarTy.numBits, U64.numBits] at *
        omega
      · intro i hi
        cases hi
        have hd : (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2^27) % 2^64 < 2^28 := by
          simp only [BitVec.toNat_sub, UScalar.bv_toNat]; simp [UScalarTy.numBits, U64.numBits] at *; omega
        have := cast_mask26 ((t.bv - f.bv) >>> 2)
        have h2 : I32.toNat 2#i32 = 2 := by decide
        simp only [core.num.U64.wrapping_sub_bv_eq, h2] at *
        exact ⟨this.1, by rw [this.2, sext26 _ hd.1 hd.2]; simp⟩
    · refine ⟨_, rfl, ?_, fun i hi => nomatch hi⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, _root_.not_and, BitVec.toNat_sub,
        UScalar.bv_toNat]
      simp [UScalarTy.numBits, U64.numBits] at *
      omega
  · refine ⟨_, rfl, ?_, fun i hi => nomatch hi⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, _root_.not_and, BitVec.toNat_sub,
      UScalar.bv_toNat]
    simp [UScalarTy.numBits, U64.numBits] at *
    omega

/-- **`imm19_offset(from, to)`** (B.cond/CBZ) is `Some` exactly when `to - from` is a multiple
    of 4 in [-2^20, 2^20), and then its field is well formed and branches from `from` to `to`. -/
theorem imm19_offset_spec (f t : Std.U64) : ∃ r, encode.imm19_offset f t = ok r ∧
    (r.isSome ↔ (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2^20) % 2^64 < 2^21) ∧
    ∀ i, r = some i → i.val < 2^19 ∧ f.bv + signExtend 64 (i.bv.setWidth 19 ++ 0#2) = t.bv := by
  simp (disch := first | decide | scalar_tac) only [encode.imm19_offset, lift, bind_ok, shr64_spec, shl64_spec]
  have e3 : (3 : Nat) = 2^2 - 1 := rfl
  have ht := t.hBounds; have hf := f.hBounds
  split <;> rename_i h1 <;> simp [UScalar.eq_equiv_bv_eq, BitVec.toNat_eq] at h1 <;>
    rw [e3, Nat.and_two_pow_sub_one_eq_mod] at h1
  · split <;> rename_i h2 <;> simp [UScalar.lt_equiv, U64.size] at h2 <;>
      simp [UScalarTy.numBits, U64.numBits, val_mk64] at h2 ht hf
    · refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Option.isSome_some, true_iff, BitVec.toNat_sub, UScalar.bv_toNat]
        simp [UScalarTy.numBits, U64.numBits] at *
        omega
      · intro i hi
        cases hi
        have hd : (t.bv - f.bv).toNat % 4 = 0 ∧ ((t.bv - f.bv).toNat + 2^20) % 2^64 < 2^21 := by
          simp only [BitVec.toNat_sub, UScalar.bv_toNat]; simp [UScalarTy.numBits, U64.numBits] at *; omega
        have := cast_mask19 ((t.bv - f.bv) >>> 2)
        have h2 : I32.toNat 2#i32 = 2 := by decide
        simp only [core.num.U64.wrapping_sub_bv_eq, h2] at *
        exact ⟨this.1, by rw [this.2, sext19 _ hd.1 hd.2]; simp⟩
    · refine ⟨_, rfl, ?_, fun i hi => nomatch hi⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, _root_.not_and, BitVec.toNat_sub,
        UScalar.bv_toNat]
      simp [UScalarTy.numBits, U64.numBits] at *
      omega
  · refine ⟨_, rfl, ?_, fun i hi => nomatch hi⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, _root_.not_and, BitVec.toNat_sub,
      UScalar.bv_toNat]
    simp [UScalarTy.numBits, U64.numBits] at *
    omega

/-- ADRP's page arithmetic plus the low 12 bits reach `t`, when the page distance fits 21 bits. -/
theorem adrp_add (f t : BitVec 64)
    (hr : (((t >>> 12) - (f >>> 12)).toNat + 2^20) % 2^64 < 2^21) :
    (f >>> 12) <<< 12 + signExtend 64 ((((t >>> 12) - (f >>> 12)) >>> 2).setWidth 19 ++
      ((t >>> 12) - (f >>> 12)).setWidth 2 ++ 0#12) + (t.setWidth 12).setWidth 64 = t := by
  apply BitVec.eq_of_toNat_eq
  have hf := f.isLt; have ht := t.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_shiftLeft] at hr ⊢
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_sub, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.zero_mod] at hr ⊢
  split <;> simp_all <;> omega

theorem cast_mask2 (y : Std.U64) :
    (UScalar.cast .U8 (y &&& 3#u64)).val < 2^2 ∧
    (UScalar.cast .U8 (y &&& 3#u64)).bv.setWidth 2 = y.bv.setWidth 2 := by
  have hv : (UScalar.cast .U8 (y &&& 3#u64)).val = y.bv.toNat % 2^2 := by
    show (y.bv.toNat &&& 3) % 2^8 = _
    rw [show (3 : Nat) = 2^2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UScalar.bv_toNat, hv]
  omega

theorem cast_mask19' (y : Std.U64) :
    (UScalar.cast .U32 (y &&& 524287#u64)).val < 2^19 ∧
    (UScalar.cast .U32 (y &&& 524287#u64)).bv.setWidth 19 = y.bv.setWidth 19 := by
  have hv : (UScalar.cast .U32 (y &&& 524287#u64)).val = y.bv.toNat % 2^19 := by
    show (y.bv.toNat &&& 524287) % 2^32 = _
    rw [show (524287 : Nat) = 2^19 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UScalar.bv_toNat, hv]
  omega

theorem cast_mask12 (y : Std.U64) :
    (UScalar.cast .U16 (y &&& 4095#u64)).val < 2^12 ∧
    ((UScalar.cast .U16 (y &&& 4095#u64)).bv.setWidth 12).setWidth 64 =
      (y.bv.setWidth 12).setWidth 64 := by
  have hv : (UScalar.cast .U16 (y &&& 4095#u64)).val = y.bv.toNat % 2^12 := by
    show (y.bv.toNat &&& 4095) % 2^16 = _
    rw [show (4095 : Nat) = 2^12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, UScalar.bv_toNat, hv]
  omega

theorem bv_mk64 (b : BitVec 64) : (⟨b⟩ : Std.U64).bv = b := rfl

/-- **`jump_long(from, to)`** is `Some` exactly when the page distance `(to >> 12) - (from >> 12)`
    fits 21 signed bits (±4 GiB). Then it is `ADRP X16 ; ADD X16, X16, #lo12 ; BR X16` with
    well-formed fields, and the ADRP and ADD fields compute `to` from an ADRP placed at `from`. -/
theorem jump_long_spec (f t : Std.U64) : ∃ r, encode.jump_long f t = ok r ∧
    (r.isSome ↔ (((t.bv >>> 12) - (f.bv >>> 12)).toNat + 2^20) % 2^64 < 2^21) ∧
    ∀ a, r = some a → ∃ immlo immhi lo12,
      a.val = [.Adr true immlo immhi .X16, .AddSubImm .X false false false lo12 .X16 .X16,
        .BrReg .Br .X16] ∧
      immlo.val < 2^2 ∧ immhi.val < 2^19 ∧ lo12.val < 2^12 ∧
      (f.bv >>> 12) <<< 12 + signExtend 64 (immhi.bv.setWidth 19 ++ immlo.bv.setWidth 2 ++ 0#12) +
        (lo12.bv.setWidth 12).setWidth 64 = t.bv := by
  simp (disch := first | decide | scalar_tac) only [encode.jump_long, lift, bind_ok, shr64_spec,
    shl64_spec]
  have h12 : I32.toNat 12#i32 = 12 := by decide
  have h2 : I32.toNat 2#i32 = 2 := by decide
  have ht := t.hBounds; have hf := f.hBounds
  simp only [h12, h2]
  split <;> rename_i h <;> simp [UScalar.lt_equiv, U64.size] at h <;>
    simp [UScalarTy.numBits, U64.numBits, val_mk64] at h ht hf
  · refine ⟨_, rfl, ?_, ?_⟩
    · simp only [Option.isSome_some, true_iff, BitVec.toNat_sub, BitVec.toNat_ushiftRight,
        UScalar.bv_toNat]
      simp [UScalarTy.numBits, U64.numBits] at *
      omega
    · intro a ha
      cases ha
      have hl := cast_mask2 (core.num.U64.wrapping_sub ⟨t.bv >>> 12⟩ ⟨f.bv >>> 12⟩)
      have hh := cast_mask19' ⟨(core.num.U64.wrapping_sub ⟨t.bv >>> 12⟩ ⟨f.bv >>> 12⟩).bv >>> 2⟩
      have hc := cast_mask12 t
      refine ⟨_, _, _, rfl, hl.1, hh.1, hc.1, ?_⟩
      rw [hl.2, hh.2, hc.2]
      simp only [core.num.U64.wrapping_sub_bv_eq, bv_mk64]
      apply adrp_add
      simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, UScalar.bv_toNat]
      simp [UScalarTy.numBits, U64.numBits] at *
      omega
  · refine ⟨_, rfl, ?_, fun a ha => nomatch ha⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, BitVec.toNat_sub,
      BitVec.toNat_ushiftRight, UScalar.bv_toNat]
    simp [UScalarTy.numBits, U64.numBits] at *
    omega

/-- `b_short` is `B` with `imm26_offset`'s field (see `imm26_offset_spec`). -/
theorem b_short_spec (f t : Std.U64) : ∃ r, encode.imm26_offset f t = ok r ∧
    encode.b_short f t = ok (r.map (.B false ·)) := by
  obtain ⟨r, hr, -⟩ := imm26_offset_spec f t
  refine ⟨r, hr, ?_⟩
  simp only [encode.b_short, hr, bind_ok]
  cases r <;> rfl

/-- `bcond_short` is `B.cond` with `imm19_offset`'s field (see `imm19_offset_spec`). -/
theorem bcond_short_spec (c : encode.Cond) (f t : Std.U64) : ∃ r, encode.imm19_offset f t = ok r ∧
    encode.bcond_short c f t = ok (r.map (.BCond c ·)) := by
  obtain ⟨r, hr, -⟩ := imm19_offset_spec f t
  refine ⟨r, hr, ?_⟩
  simp only [encode.bcond_short, hr, bind_ok]
  cases r <;> rfl

/-- `cbz_short` is `CBZ`/`CBNZ` with `imm19_offset`'s field (see `imm19_offset_spec`). -/
theorem cbz_short_spec (sf : encode.Sf) (nz : Bool) (rt : encode.Gpr) (f t : Std.U64) :
    ∃ r, encode.imm19_offset f t = ok r ∧
      encode.cbz_short sf nz rt f t = ok (r.map (.Cbz sf nz · rt)) := by
  obtain ⟨r, hr, -⟩ := imm19_offset_spec f t
  refine ⟨r, hr, ?_⟩
  simp only [encode.cbz_short, hr, bind_ok]
  cases r <;> rfl

end offsets

/-! ## Lists of emitted instructions -/

/-- Pair each emitted instruction with its well-formedness proof. -/
def toWf (xs : List encode.Inst) (h : ∀ x ∈ xs, x.WF) : List WfInst :=
  xs.attach.map fun x => ⟨x.1, h x.1 x.2⟩

@[simp] theorem toWf_val (xs : List encode.Inst) (h : ∀ x ∈ xs, x.WF) :
    (toWf xs h).map Subtype.val = xs := by
  simp [toWf]

end Refines.JamRecompArm64.Encode
