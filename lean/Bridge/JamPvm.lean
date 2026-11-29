import Aeneas
import PVM.Instr
import Generated.JamPvm.Types

/-! # PVM program data: Aeneas slices ↔ jam-lean's `PVM.Program`

The Rust takes the instruction data $\mathbf{c}$ as a `&[u8]` and the opcode bitmask $\mathbf{k}$ as a
`&[bool]`, which Aeneas models as `Slice U8` and `Slice Bool`. jam-lean's `Program` holds them as a
`ByteArray` and an `Array Bool`. The refinement theorems assume `P.code = Bridge.Pvm.byteArray code`
and `P.mask = mask.val.toArray`. -/

open Aeneas Aeneas.Std

namespace Bridge.Pvm

/-- The octets of an Aeneas `u8` slice, as a `ByteArray`. -/
def byteArray (s : Slice U8) : ByteArray := ⟨(s.val.map (fun b => UInt8.ofNat b.val)).toArray⟩

@[simp] theorem byteArray_size (s : Slice U8) : (byteArray s).size = s.length := by
  simp [byteArray, ByteArray.size, Slice.length]

theorem byteArray_getElem_toNat (s : Slice U8) (j : Nat) (h : j < (byteArray s).size) :
    (byteArray s)[j].toNat = (s.val[j]'(by simpa [Slice.length] using h)).val := by
  simp only [byteArray, ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_map]
  exact Nat.mod_eq_of_lt (by have := (s.val[j]'(by simpa [Slice.length] using h)).hBounds; scalar_tac)

/-! ## Results decided by evaluation -/

/-- `r` returns `ok x` with `p x`. A Boolean, so `decide` can check it over all inputs. -/
def okIs {α} (r : Result α) (p : α → Bool) : Bool :=
  match r.match with
  | .ok x => p x
  | _ => false

theorem okIs_spec {α} {r : Result α} {p : α → Bool} (h : okIs r p = true) : r ⦃ x => p x = true ⦄ := by
  unfold okIs at h
  split at h
  · rename_i x hx; rw [Result.match.isOk] at hx; subst hx; simpa using h
  · simp at h

theorem usize_max_lt : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]

theorem u8_ofNat_val (b : U8) : (⟨BitVec.ofNat 8 b.val⟩ : U8) = b := by
  cases b; simp [UScalar.val]

/-! ## Instructions: `jam_pvm.instr.Instr` ↔ `PVM.Instr` -/

open jam_pvm

/-- `ArgFormat` in jam-lean. -/
def ArgFormat.toLean : instr.ArgFormat → PVM.ArgFormat
  | .NoArgs => .noArgs
  | .OneImm => .oneImm
  | .RegExtImm => .regExtImm
  | .TwoImm => .twoImm
  | .OneOffset => .oneOffset
  | .RegImm => .regImm
  | .RegTwoImm => .regTwoImm
  | .RegImmOffset => .regImmOffset
  | .TwoReg => .twoReg
  | .TwoRegImm => .twoRegImm
  | .TwoRegOffset => .twoRegOffset
  | .TwoRegTwoImm => .twoRegTwoImm
  | .ThreeReg => .threeReg

/-- `NoArgsOp` in jam-lean. -/
def NoArgsOp.toLean : instr.NoArgsOp → PVM.NoArgsOp
  | .Trap => .trap
  | .Fallthrough => .fallthrough
  | .Unlikely => .unlikely

/-- `OneImmOp` in jam-lean. -/
def OneImmOp.toLean : instr.OneImmOp → PVM.OneImmOp
  | .Ecalli => .ecalli

/-- `RegExtImmOp` in jam-lean. -/
def RegExtImmOp.toLean : instr.RegExtImmOp → PVM.RegExtImmOp
  | .LoadImm64 => .loadImm64

/-- `TwoImmOp` in jam-lean. -/
def TwoImmOp.toLean : instr.TwoImmOp → PVM.TwoImmOp
  | .StoreImmU8 => .storeImmU8
  | .StoreImmU16 => .storeImmU16
  | .StoreImmU32 => .storeImmU32
  | .StoreImmU64 => .storeImmU64

/-- `OneOffsetOp` in jam-lean. -/
def OneOffsetOp.toLean : instr.OneOffsetOp → PVM.OneOffsetOp
  | .Jump => .jump

/-- `RegImmOp` in jam-lean. -/
def RegImmOp.toLean : instr.RegImmOp → PVM.RegImmOp
  | .JumpInd => .jumpInd
  | .LoadImm => .loadImm
  | .LoadU8 => .loadU8
  | .LoadI8 => .loadI8
  | .LoadU16 => .loadU16
  | .LoadI16 => .loadI16
  | .LoadU32 => .loadU32
  | .LoadI32 => .loadI32
  | .LoadU64 => .loadU64
  | .StoreU8 => .storeU8
  | .StoreU16 => .storeU16
  | .StoreU32 => .storeU32
  | .StoreU64 => .storeU64

/-- `RegTwoImmOp` in jam-lean. -/
def RegTwoImmOp.toLean : instr.RegTwoImmOp → PVM.RegTwoImmOp
  | .StoreImmIndU8 => .storeImmIndU8
  | .StoreImmIndU16 => .storeImmIndU16
  | .StoreImmIndU32 => .storeImmIndU32
  | .StoreImmIndU64 => .storeImmIndU64

/-- `RegImmOffsetOp` in jam-lean. -/
def RegImmOffsetOp.toLean : instr.RegImmOffsetOp → PVM.RegImmOffsetOp
  | .LoadImmJump => .loadImmJump
  | .BranchEqImm => .branchEqImm
  | .BranchNeImm => .branchNeImm
  | .BranchLtUImm => .branchLtUImm
  | .BranchLeUImm => .branchLeUImm
  | .BranchGeUImm => .branchGeUImm
  | .BranchGtUImm => .branchGtUImm
  | .BranchLtSImm => .branchLtSImm
  | .BranchLeSImm => .branchLeSImm
  | .BranchGeSImm => .branchGeSImm
  | .BranchGtSImm => .branchGtSImm

/-- `TwoRegOp` in jam-lean. -/
def TwoRegOp.toLean : instr.TwoRegOp → PVM.TwoRegOp
  | .MoveReg => .moveReg
  | .CountSetBits64 => .countSetBits64
  | .CountSetBits32 => .countSetBits32
  | .LeadingZeroBits64 => .leadingZeroBits64
  | .LeadingZeroBits32 => .leadingZeroBits32
  | .TrailingZeroBits64 => .trailingZeroBits64
  | .TrailingZeroBits32 => .trailingZeroBits32
  | .SignExtend8 => .signExtend8
  | .SignExtend16 => .signExtend16
  | .ZeroExtend16 => .zeroExtend16
  | .ReverseBytes => .reverseBytes

/-- `TwoRegImmOp` in jam-lean. -/
def TwoRegImmOp.toLean : instr.TwoRegImmOp → PVM.TwoRegImmOp
  | .StoreIndU8 => .storeIndU8
  | .StoreIndU16 => .storeIndU16
  | .StoreIndU32 => .storeIndU32
  | .StoreIndU64 => .storeIndU64
  | .LoadIndU8 => .loadIndU8
  | .LoadIndI8 => .loadIndI8
  | .LoadIndU16 => .loadIndU16
  | .LoadIndI16 => .loadIndI16
  | .LoadIndU32 => .loadIndU32
  | .LoadIndI32 => .loadIndI32
  | .LoadIndU64 => .loadIndU64
  | .AddImm32 => .addImm32
  | .AndImm => .andImm
  | .XorImm => .xorImm
  | .OrImm => .orImm
  | .MulImm32 => .mulImm32
  | .SetLtUImm => .setLtUImm
  | .SetLtSImm => .setLtSImm
  | .ShloLImm32 => .shloLImm32
  | .ShloRImm32 => .shloRImm32
  | .SharRImm32 => .sharRImm32
  | .NegAddImm32 => .negAddImm32
  | .SetGtUImm => .setGtUImm
  | .SetGtSImm => .setGtSImm
  | .ShloLImmAlt32 => .shloLImmAlt32
  | .ShloRImmAlt32 => .shloRImmAlt32
  | .SharRImmAlt32 => .sharRImmAlt32
  | .CmovIzImm => .cmovIzImm
  | .CmovNzImm => .cmovNzImm
  | .AddImm64 => .addImm64
  | .MulImm64 => .mulImm64
  | .ShloLImm64 => .shloLImm64
  | .ShloRImm64 => .shloRImm64
  | .SharRImm64 => .sharRImm64
  | .NegAddImm64 => .negAddImm64
  | .ShloLImmAlt64 => .shloLImmAlt64
  | .ShloRImmAlt64 => .shloRImmAlt64
  | .SharRImmAlt64 => .sharRImmAlt64
  | .RotR64Imm => .rotR64Imm
  | .RotR64ImmAlt => .rotR64ImmAlt
  | .RotR32Imm => .rotR32Imm
  | .RotR32ImmAlt => .rotR32ImmAlt

/-- `TwoRegOffsetOp` in jam-lean. -/
def TwoRegOffsetOp.toLean : instr.TwoRegOffsetOp → PVM.TwoRegOffsetOp
  | .BranchEq => .branchEq
  | .BranchNe => .branchNe
  | .BranchLtU => .branchLtU
  | .BranchLtS => .branchLtS
  | .BranchGeU => .branchGeU
  | .BranchGeS => .branchGeS

/-- `TwoRegTwoImmOp` in jam-lean. -/
def TwoRegTwoImmOp.toLean : instr.TwoRegTwoImmOp → PVM.TwoRegTwoImmOp
  | .LoadImmJumpInd => .loadImmJumpInd

/-- `ThreeRegOp` in jam-lean. -/
def ThreeRegOp.toLean : instr.ThreeRegOp → PVM.ThreeRegOp
  | .Add32 => .add32
  | .Sub32 => .sub32
  | .Mul32 => .mul32
  | .DivU32 => .divU32
  | .DivS32 => .divS32
  | .RemU32 => .remU32
  | .RemS32 => .remS32
  | .ShloL32 => .shloL32
  | .ShloR32 => .shloR32
  | .SharR32 => .sharR32
  | .Add64 => .add64
  | .Sub64 => .sub64
  | .Mul64 => .mul64
  | .DivU64 => .divU64
  | .DivS64 => .divS64
  | .RemU64 => .remU64
  | .RemS64 => .remS64
  | .ShloL64 => .shloL64
  | .ShloR64 => .shloR64
  | .SharR64 => .sharR64
  | .And => .and
  | .Xor => .xor
  | .Or => .or
  | .MulUpperSS => .mulUpperSS
  | .MulUpperUU => .mulUpperUU
  | .MulUpperSU => .mulUpperSU
  | .SetLtU => .setLtU
  | .SetLtS => .setLtS
  | .CmovIz => .cmovIz
  | .CmovNz => .cmovNz
  | .RotL64 => .rotL64
  | .RotL32 => .rotL32
  | .RotR64 => .rotR64
  | .RotR32 => .rotR32
  | .AndInv => .andInv
  | .OrInv => .orInv
  | .Xnor => .xnor
  | .Max => .max
  | .MaxU => .maxU
  | .Min => .min
  | .MinU => .minU

/-- A Rust register (`enum Reg`, 13 variants) as jam-lean's $\mathbb{N}_{13}$, variant by variant. -/
def reg : instr.Reg → PVM.RegIdx
  | .R0 => 0
  | .R1 => 1
  | .R2 => 2
  | .R3 => 3
  | .R4 => 4
  | .R5 => 5
  | .R6 => 6
  | .R7 => 7
  | .R8 => 8
  | .R9 => 9
  | .R10 => 10
  | .R11 => 11
  | .R12 => 12

/-- A decoded Rust instruction in jam-lean: immediates as `UInt64`, offsets as `Int`. -/
def Instr.toLean : instr.Instr → PVM.Instr
  | .NoArgs o => .noArgs (NoArgsOp.toLean o)
  | .OneImm o x => .oneImm (OneImmOp.toLean o) (UInt64.ofNat x.val)
  | .RegExtImm o a x => .regExtImm (RegExtImmOp.toLean o) (reg a) (UInt64.ofNat x.val)
  | .TwoImm o x y => .twoImm (TwoImmOp.toLean o) (UInt64.ofNat x.val) (UInt64.ofNat y.val)
  | .OneOffset o x => .oneOffset (OneOffsetOp.toLean o) x.val
  | .RegImm o a x => .regImm (RegImmOp.toLean o) (reg a) (UInt64.ofNat x.val)
  | .RegTwoImm o a x y =>
    .regTwoImm (RegTwoImmOp.toLean o) (reg a) (UInt64.ofNat x.val) (UInt64.ofNat y.val)
  | .RegImmOffset o a x y => .regImmOffset (RegImmOffsetOp.toLean o) (reg a) (UInt64.ofNat x.val) y.val
  | .TwoReg o d a => .twoReg (TwoRegOp.toLean o) (reg d) (reg a)
  | .TwoRegImm o a b x => .twoRegImm (TwoRegImmOp.toLean o) (reg a) (reg b) (UInt64.ofNat x.val)
  | .TwoRegOffset o a b x => .twoRegOffset (TwoRegOffsetOp.toLean o) (reg a) (reg b) x.val
  | .TwoRegTwoImm o a b x y =>
    .twoRegTwoImm (TwoRegTwoImmOp.toLean o) (reg a) (reg b) (UInt64.ofNat x.val) (UInt64.ofNat y.val)
  | .ThreeReg o a b d => .threeReg (ThreeRegOp.toLean o) (reg a) (reg b) (reg d)


/-! ## The bridges are lossless: left inverses and injectivity -/

/-- Left inverse of `ArgFormat.toLean`. -/
def ArgFormat.ofLean : PVM.ArgFormat → instr.ArgFormat
  | .noArgs => .NoArgs
  | .oneImm => .OneImm
  | .regExtImm => .RegExtImm
  | .twoImm => .TwoImm
  | .oneOffset => .OneOffset
  | .regImm => .RegImm
  | .regTwoImm => .RegTwoImm
  | .regImmOffset => .RegImmOffset
  | .twoReg => .TwoReg
  | .twoRegImm => .TwoRegImm
  | .twoRegOffset => .TwoRegOffset
  | .twoRegTwoImm => .TwoRegTwoImm
  | .threeReg => .ThreeReg

theorem ArgFormat.ofLean_toLean (o : instr.ArgFormat) : ArgFormat.ofLean (ArgFormat.toLean o) = o := by
  cases o <;> rfl

theorem ArgFormat.toLean_injective : Function.Injective ArgFormat.toLean :=
  Function.LeftInverse.injective ArgFormat.ofLean_toLean

/-- Left inverse of `NoArgsOp.toLean`. -/
def NoArgsOp.ofLean : PVM.NoArgsOp → instr.NoArgsOp
  | .trap => .Trap
  | .fallthrough => .Fallthrough
  | .unlikely => .Unlikely

theorem NoArgsOp.ofLean_toLean (o : instr.NoArgsOp) : NoArgsOp.ofLean (NoArgsOp.toLean o) = o := by
  cases o <;> rfl

theorem NoArgsOp.toLean_injective : Function.Injective NoArgsOp.toLean :=
  Function.LeftInverse.injective NoArgsOp.ofLean_toLean

/-- Left inverse of `OneImmOp.toLean`. -/
def OneImmOp.ofLean : PVM.OneImmOp → instr.OneImmOp
  | .ecalli => .Ecalli

theorem OneImmOp.ofLean_toLean (o : instr.OneImmOp) : OneImmOp.ofLean (OneImmOp.toLean o) = o := by
  cases o; rfl

theorem OneImmOp.toLean_injective : Function.Injective OneImmOp.toLean :=
  Function.LeftInverse.injective OneImmOp.ofLean_toLean

/-- Left inverse of `RegExtImmOp.toLean`. -/
def RegExtImmOp.ofLean : PVM.RegExtImmOp → instr.RegExtImmOp
  | .loadImm64 => .LoadImm64

theorem RegExtImmOp.ofLean_toLean (o : instr.RegExtImmOp) : RegExtImmOp.ofLean (RegExtImmOp.toLean o) = o := by
  cases o; rfl

theorem RegExtImmOp.toLean_injective : Function.Injective RegExtImmOp.toLean :=
  Function.LeftInverse.injective RegExtImmOp.ofLean_toLean

/-- Left inverse of `TwoImmOp.toLean`. -/
def TwoImmOp.ofLean : PVM.TwoImmOp → instr.TwoImmOp
  | .storeImmU8 => .StoreImmU8
  | .storeImmU16 => .StoreImmU16
  | .storeImmU32 => .StoreImmU32
  | .storeImmU64 => .StoreImmU64

theorem TwoImmOp.ofLean_toLean (o : instr.TwoImmOp) : TwoImmOp.ofLean (TwoImmOp.toLean o) = o := by
  cases o <;> rfl

theorem TwoImmOp.toLean_injective : Function.Injective TwoImmOp.toLean :=
  Function.LeftInverse.injective TwoImmOp.ofLean_toLean

/-- Left inverse of `OneOffsetOp.toLean`. -/
def OneOffsetOp.ofLean : PVM.OneOffsetOp → instr.OneOffsetOp
  | .jump => .Jump

theorem OneOffsetOp.ofLean_toLean (o : instr.OneOffsetOp) : OneOffsetOp.ofLean (OneOffsetOp.toLean o) = o := by
  cases o; rfl

theorem OneOffsetOp.toLean_injective : Function.Injective OneOffsetOp.toLean :=
  Function.LeftInverse.injective OneOffsetOp.ofLean_toLean

/-- Left inverse of `RegImmOp.toLean`. -/
def RegImmOp.ofLean : PVM.RegImmOp → instr.RegImmOp
  | .jumpInd => .JumpInd
  | .loadImm => .LoadImm
  | .loadU8 => .LoadU8
  | .loadI8 => .LoadI8
  | .loadU16 => .LoadU16
  | .loadI16 => .LoadI16
  | .loadU32 => .LoadU32
  | .loadI32 => .LoadI32
  | .loadU64 => .LoadU64
  | .storeU8 => .StoreU8
  | .storeU16 => .StoreU16
  | .storeU32 => .StoreU32
  | .storeU64 => .StoreU64

theorem RegImmOp.ofLean_toLean (o : instr.RegImmOp) : RegImmOp.ofLean (RegImmOp.toLean o) = o := by
  cases o <;> rfl

theorem RegImmOp.toLean_injective : Function.Injective RegImmOp.toLean :=
  Function.LeftInverse.injective RegImmOp.ofLean_toLean

/-- Left inverse of `RegTwoImmOp.toLean`. -/
def RegTwoImmOp.ofLean : PVM.RegTwoImmOp → instr.RegTwoImmOp
  | .storeImmIndU8 => .StoreImmIndU8
  | .storeImmIndU16 => .StoreImmIndU16
  | .storeImmIndU32 => .StoreImmIndU32
  | .storeImmIndU64 => .StoreImmIndU64

theorem RegTwoImmOp.ofLean_toLean (o : instr.RegTwoImmOp) : RegTwoImmOp.ofLean (RegTwoImmOp.toLean o) = o := by
  cases o <;> rfl

theorem RegTwoImmOp.toLean_injective : Function.Injective RegTwoImmOp.toLean :=
  Function.LeftInverse.injective RegTwoImmOp.ofLean_toLean

/-- Left inverse of `RegImmOffsetOp.toLean`. -/
def RegImmOffsetOp.ofLean : PVM.RegImmOffsetOp → instr.RegImmOffsetOp
  | .loadImmJump => .LoadImmJump
  | .branchEqImm => .BranchEqImm
  | .branchNeImm => .BranchNeImm
  | .branchLtUImm => .BranchLtUImm
  | .branchLeUImm => .BranchLeUImm
  | .branchGeUImm => .BranchGeUImm
  | .branchGtUImm => .BranchGtUImm
  | .branchLtSImm => .BranchLtSImm
  | .branchLeSImm => .BranchLeSImm
  | .branchGeSImm => .BranchGeSImm
  | .branchGtSImm => .BranchGtSImm

theorem RegImmOffsetOp.ofLean_toLean (o : instr.RegImmOffsetOp) : RegImmOffsetOp.ofLean (RegImmOffsetOp.toLean o) = o := by
  cases o <;> rfl

theorem RegImmOffsetOp.toLean_injective : Function.Injective RegImmOffsetOp.toLean :=
  Function.LeftInverse.injective RegImmOffsetOp.ofLean_toLean

/-- Left inverse of `TwoRegOp.toLean`. -/
def TwoRegOp.ofLean : PVM.TwoRegOp → instr.TwoRegOp
  | .moveReg => .MoveReg
  | .countSetBits64 => .CountSetBits64
  | .countSetBits32 => .CountSetBits32
  | .leadingZeroBits64 => .LeadingZeroBits64
  | .leadingZeroBits32 => .LeadingZeroBits32
  | .trailingZeroBits64 => .TrailingZeroBits64
  | .trailingZeroBits32 => .TrailingZeroBits32
  | .signExtend8 => .SignExtend8
  | .signExtend16 => .SignExtend16
  | .zeroExtend16 => .ZeroExtend16
  | .reverseBytes => .ReverseBytes

theorem TwoRegOp.ofLean_toLean (o : instr.TwoRegOp) : TwoRegOp.ofLean (TwoRegOp.toLean o) = o := by
  cases o <;> rfl

theorem TwoRegOp.toLean_injective : Function.Injective TwoRegOp.toLean :=
  Function.LeftInverse.injective TwoRegOp.ofLean_toLean

/-- Left inverse of `TwoRegImmOp.toLean`. -/
def TwoRegImmOp.ofLean : PVM.TwoRegImmOp → instr.TwoRegImmOp
  | .storeIndU8 => .StoreIndU8
  | .storeIndU16 => .StoreIndU16
  | .storeIndU32 => .StoreIndU32
  | .storeIndU64 => .StoreIndU64
  | .loadIndU8 => .LoadIndU8
  | .loadIndI8 => .LoadIndI8
  | .loadIndU16 => .LoadIndU16
  | .loadIndI16 => .LoadIndI16
  | .loadIndU32 => .LoadIndU32
  | .loadIndI32 => .LoadIndI32
  | .loadIndU64 => .LoadIndU64
  | .addImm32 => .AddImm32
  | .andImm => .AndImm
  | .xorImm => .XorImm
  | .orImm => .OrImm
  | .mulImm32 => .MulImm32
  | .setLtUImm => .SetLtUImm
  | .setLtSImm => .SetLtSImm
  | .shloLImm32 => .ShloLImm32
  | .shloRImm32 => .ShloRImm32
  | .sharRImm32 => .SharRImm32
  | .negAddImm32 => .NegAddImm32
  | .setGtUImm => .SetGtUImm
  | .setGtSImm => .SetGtSImm
  | .shloLImmAlt32 => .ShloLImmAlt32
  | .shloRImmAlt32 => .ShloRImmAlt32
  | .sharRImmAlt32 => .SharRImmAlt32
  | .cmovIzImm => .CmovIzImm
  | .cmovNzImm => .CmovNzImm
  | .addImm64 => .AddImm64
  | .mulImm64 => .MulImm64
  | .shloLImm64 => .ShloLImm64
  | .shloRImm64 => .ShloRImm64
  | .sharRImm64 => .SharRImm64
  | .negAddImm64 => .NegAddImm64
  | .shloLImmAlt64 => .ShloLImmAlt64
  | .shloRImmAlt64 => .ShloRImmAlt64
  | .sharRImmAlt64 => .SharRImmAlt64
  | .rotR64Imm => .RotR64Imm
  | .rotR64ImmAlt => .RotR64ImmAlt
  | .rotR32Imm => .RotR32Imm
  | .rotR32ImmAlt => .RotR32ImmAlt

theorem TwoRegImmOp.ofLean_toLean (o : instr.TwoRegImmOp) : TwoRegImmOp.ofLean (TwoRegImmOp.toLean o) = o := by
  cases o <;> rfl

theorem TwoRegImmOp.toLean_injective : Function.Injective TwoRegImmOp.toLean :=
  Function.LeftInverse.injective TwoRegImmOp.ofLean_toLean

/-- Left inverse of `TwoRegOffsetOp.toLean`. -/
def TwoRegOffsetOp.ofLean : PVM.TwoRegOffsetOp → instr.TwoRegOffsetOp
  | .branchEq => .BranchEq
  | .branchNe => .BranchNe
  | .branchLtU => .BranchLtU
  | .branchLtS => .BranchLtS
  | .branchGeU => .BranchGeU
  | .branchGeS => .BranchGeS

theorem TwoRegOffsetOp.ofLean_toLean (o : instr.TwoRegOffsetOp) : TwoRegOffsetOp.ofLean (TwoRegOffsetOp.toLean o) = o := by
  cases o <;> rfl

theorem TwoRegOffsetOp.toLean_injective : Function.Injective TwoRegOffsetOp.toLean :=
  Function.LeftInverse.injective TwoRegOffsetOp.ofLean_toLean

/-- Left inverse of `TwoRegTwoImmOp.toLean`. -/
def TwoRegTwoImmOp.ofLean : PVM.TwoRegTwoImmOp → instr.TwoRegTwoImmOp
  | .loadImmJumpInd => .LoadImmJumpInd

theorem TwoRegTwoImmOp.ofLean_toLean (o : instr.TwoRegTwoImmOp) : TwoRegTwoImmOp.ofLean (TwoRegTwoImmOp.toLean o) = o := by
  cases o; rfl

theorem TwoRegTwoImmOp.toLean_injective : Function.Injective TwoRegTwoImmOp.toLean :=
  Function.LeftInverse.injective TwoRegTwoImmOp.ofLean_toLean

/-- Left inverse of `ThreeRegOp.toLean`. -/
def ThreeRegOp.ofLean : PVM.ThreeRegOp → instr.ThreeRegOp
  | .add32 => .Add32
  | .sub32 => .Sub32
  | .mul32 => .Mul32
  | .divU32 => .DivU32
  | .divS32 => .DivS32
  | .remU32 => .RemU32
  | .remS32 => .RemS32
  | .shloL32 => .ShloL32
  | .shloR32 => .ShloR32
  | .sharR32 => .SharR32
  | .add64 => .Add64
  | .sub64 => .Sub64
  | .mul64 => .Mul64
  | .divU64 => .DivU64
  | .divS64 => .DivS64
  | .remU64 => .RemU64
  | .remS64 => .RemS64
  | .shloL64 => .ShloL64
  | .shloR64 => .ShloR64
  | .sharR64 => .SharR64
  | .and => .And
  | .xor => .Xor
  | .or => .Or
  | .mulUpperSS => .MulUpperSS
  | .mulUpperUU => .MulUpperUU
  | .mulUpperSU => .MulUpperSU
  | .setLtU => .SetLtU
  | .setLtS => .SetLtS
  | .cmovIz => .CmovIz
  | .cmovNz => .CmovNz
  | .rotL64 => .RotL64
  | .rotL32 => .RotL32
  | .rotR64 => .RotR64
  | .rotR32 => .RotR32
  | .andInv => .AndInv
  | .orInv => .OrInv
  | .xnor => .Xnor
  | .max => .Max
  | .maxU => .MaxU
  | .min => .Min
  | .minU => .MinU

theorem ThreeRegOp.ofLean_toLean (o : instr.ThreeRegOp) : ThreeRegOp.ofLean (ThreeRegOp.toLean o) = o := by
  cases o <;> rfl

theorem ThreeRegOp.toLean_injective : Function.Injective ThreeRegOp.toLean :=
  Function.LeftInverse.injective ThreeRegOp.ofLean_toLean

/-- Left inverse of `reg`. -/
def regOfLean (k : PVM.RegIdx) : instr.Reg :=
  match k with
  | ⟨0, _⟩ => .R0
  | ⟨1, _⟩ => .R1
  | ⟨2, _⟩ => .R2
  | ⟨3, _⟩ => .R3
  | ⟨4, _⟩ => .R4
  | ⟨5, _⟩ => .R5
  | ⟨6, _⟩ => .R6
  | ⟨7, _⟩ => .R7
  | ⟨8, _⟩ => .R8
  | ⟨9, _⟩ => .R9
  | ⟨10, _⟩ => .R10
  | ⟨11, _⟩ => .R11
  | ⟨12, _⟩ => .R12

theorem regOfLean_reg (r : instr.Reg) : regOfLean (reg r) = r := by
  cases r <;> rfl

theorem reg_injective : Function.Injective reg :=
  Function.LeftInverse.injective regOfLean_reg

theorem u64_ofNat_injective (x y : U64) (h : UInt64.ofNat x.val = UInt64.ofNat y.val) : x = y := by
  have hx : x.val < 2 ^ 64 := by have := x.hBounds; simpa [U64.size, U64.numBits] using this
  have hy : y.val < 2 ^ 64 := by have := y.hBounds; simpa [U64.size, U64.numBits] using this
  have := congrArg UInt64.toNat h
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  scalar_tac

theorem i128_val_injective (x y : I128) (h : x.val = y.val) : x = y := by scalar_tac

theorem u64_ofNat_inj (x y : U64) : UInt64.ofNat x.val = UInt64.ofNat y.val ↔ x = y :=
  ⟨u64_ofNat_injective x y, fun h => h ▸ rfl⟩

theorem i128_val_inj (x y : I128) : x.val = y.val ↔ x = y :=
  ⟨i128_val_injective x y, fun h => h ▸ rfl⟩

/-- A decoded Rust instruction is determined by its jam-lean image. -/
theorem Instr.toLean_injective : Function.Injective Instr.toLean := by
  intro a b h
  cases a <;> cases b <;> simp only [Instr.toLean, reduceCtorEq, PVM.Instr.noArgs.injEq,
    PVM.Instr.oneImm.injEq, PVM.Instr.regExtImm.injEq, PVM.Instr.twoImm.injEq,
    PVM.Instr.oneOffset.injEq, PVM.Instr.regImm.injEq, PVM.Instr.regTwoImm.injEq,
    PVM.Instr.regImmOffset.injEq, PVM.Instr.twoReg.injEq, PVM.Instr.twoRegImm.injEq,
    PVM.Instr.twoRegOffset.injEq, PVM.Instr.twoRegTwoImm.injEq, PVM.Instr.threeReg.injEq,
    NoArgsOp.toLean_injective.eq_iff, OneImmOp.toLean_injective.eq_iff, RegExtImmOp.toLean_injective.eq_iff, TwoImmOp.toLean_injective.eq_iff, OneOffsetOp.toLean_injective.eq_iff, RegImmOp.toLean_injective.eq_iff, RegTwoImmOp.toLean_injective.eq_iff, RegImmOffsetOp.toLean_injective.eq_iff, TwoRegOp.toLean_injective.eq_iff, TwoRegImmOp.toLean_injective.eq_iff, TwoRegOffsetOp.toLean_injective.eq_iff, TwoRegTwoImmOp.toLean_injective.eq_iff, ThreeRegOp.toLean_injective.eq_iff, reg_injective.eq_iff, u64_ofNat_inj, i128_val_inj] at h ⊢ <;>
    simp_all

/-- Reading octets is lossless. -/
theorem byteArray_injective : Function.Injective byteArray := by
  intro s t h
  have hf : Function.Injective (fun b : U8 => UInt8.ofNat b.val) := by
    intro x y hxy
    have hx : x.val < 256 := by have := x.hBounds; simpa [U8.size, U8.numBits] using this
    have hy : y.val < 256 := by have := y.hBounds; simpa [U8.size, U8.numBits] using this
    have := congrArg UInt8.toNat hxy
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    scalar_tac
  have hl : s.val.map (fun b : U8 => UInt8.ofNat b.val) = t.val.map (fun b : U8 => UInt8.ofNat b.val) := by
    have := congrArg (fun b : ByteArray => b.data.toList) h
    simpa [byteArray] using this
  exact (Slice.eq_iff s t).mpr (List.map_injective_iff.mpr hf hl)

end Bridge.Pvm
