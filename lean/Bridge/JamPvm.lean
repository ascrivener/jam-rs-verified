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

/-- A Rust register index as jam-lean's $\mathbb{N}_{13}$ ($\min(12, r)$; the Rust keeps `r ≤ 12`). -/
def reg (r : U8) : PVM.RegIdx := PVM.regIdx r.val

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

end Bridge.Pvm
