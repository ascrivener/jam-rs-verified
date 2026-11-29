import Spec.JamPvm.Alu
import Spec.JamPvm.Exec
import Spec.Recomp.Step

/-! # The ALU rows as `BitVec 64` operations (docs/recompiler-core.md §6.2 item 3)

jam-lean states `threeRegAlu`, `twoRegImmAlu` and `twoRegAlu` over ℕ and ℤ. A machine
template computes on 64-bit words. Each `row_<op>_bv` here restates one row, for register values
`x y z : UInt64`, as a `BitVec 64` expression of `x.toBitVec`, `y.toBitVec`, `z.toBitVec`. The
statement is about the register value jam-lean stores, `UInt64.ofNat (row …)`.

Target-neutral: nothing here mentions an ISA. Proofs go through the `Spec.Pvm.row_*` facts of
`Spec/JamPvm/Alu.lean`, never jam-lean's definitions. -/

namespace Spec.Pvm

open PVM PVM.Num PVM.Exec

/-! ## Registers -/

/-- Reading a register after writing one. -/
theorem regs_get_set (ω : Regs) (d k : RegIdx) (v : UInt64) :
    Regs.get (ω.set d v) k = if k = d then v else ω.get k := by
  simp only [Regs.get]
  by_cases h : k = d
  · subst h; simp
  · simp only [h, ite_false]
    simp only [Fin.getElem_fin]
    rw [Vector.getElem_set_ne]; exact fun e => h (Fin.ext e).symm

/-! ## The gas-free step on a non-memory ALU row

`Program.freeStep` (Ψ₁ without the gas stage) on a three-register, two-register or
two-register-immediate ALU row: ▸ to ı + 1 + skip(ı), one register written, memory unchanged.
Corollaries of the core's `Spec.Recomp.freeStep_nonmem`. -/

theorem freeStep_threeReg (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (op : ThreeRegOp)
    (a b d : RegIdx) (h : P.decode i = some (.threeReg op a b d)) :
    P.freeStep i ω μ = (.cont, P.next i,
      ω.set d (UInt64.ofNat (threeRegAlu op (ω.get a).toNat (ω.get b).toNat (ω.get d).toNat)), μ) := by
  rw [Spec.Recomp.freeStep_nonmem P i ω μ h rfl, exec_threeReg]

theorem freeStep_twoReg (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (op : TwoRegOp)
    (d a : RegIdx) (h : P.decode i = some (.twoReg op d a)) :
    P.freeStep i ω μ = (.cont, P.next i,
      ω.set d (UInt64.ofNat (twoRegAlu op (ω.get a).toNat)), μ) := by
  rw [Spec.Recomp.freeStep_nonmem P i ω μ h rfl, exec_twoReg]

theorem freeStep_twoRegImm (P : Program) (i : Nat) (ω : Regs) (μ : Memory) (op : TwoRegImmOp)
    (a b : RegIdx) (x : UInt64) (v : Nat)
    (hv : twoRegImmAlu op (ω.get a).toNat (ω.get b).toNat x.toNat = some v)
    (h : P.decode i = some (.twoRegImm op a b x)) :
    P.freeStep i ω μ = (.cont, P.next i, ω.set a (UInt64.ofNat v), μ) := by
  rw [Spec.Recomp.freeStep_nonmem P i ω μ h (by cases op <;> first | rfl | simp [twoRegImmAlu] at hv), exec_twoRegImm P i ω μ op a b x v hv]

/-! ## ALU rows do not end a block -/

theorem zeta_lt (P : Program) (i : Nat) : P.zeta i < 256 := by
  unfold Program.zeta
  cases h : P.code[i]? with
  | none => simp
  | some v => simpa using v.toBitVec.isLt

/-- The decoded form fixes the argument format of ζ_ı. -/
theorem formatOf_of_decode_threeReg (P : Program) (i : Nat) (op : ThreeRegOp) (a b d : RegIdx)
    (h : P.decode i = some (.threeReg op a b d)) : formatOf? (P.zeta i) = some .threeReg := by
  cases hf : formatOf? (P.zeta i) with
  | none => simp [Program.decode, hf] at h
  | some f => cases f <;> simp [Program.decode, hf] at h ⊢

theorem formatOf_of_decode_twoReg (P : Program) (i : Nat) (op : TwoRegOp) (d a : RegIdx)
    (h : P.decode i = some (.twoReg op d a)) : formatOf? (P.zeta i) = some .twoReg := by
  cases hf : formatOf? (P.zeta i) with
  | none => simp [Program.decode, hf] at h
  | some f => cases f <;> simp [Program.decode, hf] at h ⊢

theorem formatOf_of_decode_twoRegImm (P : Program) (i : Nat) (op : TwoRegImmOp) (a b : RegIdx)
    (x : UInt64) (h : P.decode i = some (.twoRegImm op a b x)) :
    formatOf? (P.zeta i) = some .twoRegImm := by
  cases hf : formatOf? (P.zeta i) with
  | none => simp [Program.decode, hf] at h
  | some f => cases f <;> simp [Program.decode, hf] at h ⊢

theorem isTerminator_of_format (n : Nat) (hn : n < 256) (f : ArgFormat)
    (hf : f = .threeReg ∨ f = .twoReg ∨ f = .twoRegImm) (h : formatOf? n = some f) :
    isTerminator n = false := by
  have key : ∀ n, n < 256 → (formatOf? n = some .threeReg ∨ formatOf? n = some .twoReg ∨
      formatOf? n = some .twoRegImm) → isTerminator n = false := by decide +kernel
  apply key n hn
  rcases hf with rfl | rfl | rfl <;> simp [h]

theorem isTerminator_of_decode_threeReg (P : Program) (i : Nat) (op : ThreeRegOp) (a b d : RegIdx)
    (h : P.decode i = some (.threeReg op a b d)) : isTerminator (P.zeta i) = false :=
  isTerminator_of_format _ (zeta_lt P i) _ (.inl rfl) (formatOf_of_decode_threeReg P i op a b d h)

theorem isTerminator_of_decode_twoReg (P : Program) (i : Nat) (op : TwoRegOp) (d a : RegIdx)
    (h : P.decode i = some (.twoReg op d a)) : isTerminator (P.zeta i) = false :=
  isTerminator_of_format _ (zeta_lt P i) _ (.inr (.inl rfl)) (formatOf_of_decode_twoReg P i op d a h)

theorem isTerminator_of_decode_twoRegImm (P : Program) (i : Nat) (op : TwoRegImmOp) (a b : RegIdx)
    (x : UInt64) (h : P.decode i = some (.twoRegImm op a b x)) : isTerminator (P.zeta i) = false :=
  isTerminator_of_format _ (zeta_lt P i) _ (.inr (.inr rfl))
    (formatOf_of_decode_twoRegImm P i op a b x h)

/-! ## Three-register rows (§A.5.13) -/

section three
variable (x y z : UInt64)

theorem row_add64_bv :
    (UInt64.ofNat (threeRegAlu .add64 x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec + y.toBitVec := by
  rw [row_add64]; apply BitVec.eq_of_toNat_eq; simp

/-- A register value read back through `UInt64.ofNat` of a `BitVec`'s value. -/
theorem ofNat_toNat_bv (v : BitVec 64) : (UInt64.ofNat v.toNat).toBitVec = v := by
  apply BitVec.eq_of_toNat_eq; simp

theorem bv_of_toNat (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

theorem toBitVec_ofNat (n : Nat) : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem row_sub64_bv :
    (UInt64.ofNat (threeRegAlu .sub64 x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec - y.toBitVec := by
  rw [row_sub64, toBitVec_ofNat]; apply BitVec.eq_of_toNat_eq
  have hy : y.toNat < 18446744073709551616 := y.toNat_lt_size
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
  omega

theorem row_mul64_bv :
    (UInt64.ofNat (threeRegAlu .mul64 x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec * y.toBitVec := by
  rw [row_mul64]; apply BitVec.eq_of_toNat_eq; simp

theorem row_and_bv :
    (UInt64.ofNat (threeRegAlu .and x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec &&& y.toBitVec := by
  rw [row_and, bitwise_and _ _ x.toNat_lt_size y.toNat_lt_size]
  rw [ofNat_toNat_bv, bv_of_toNat, bv_of_toNat]

theorem row_or_bv :
    (UInt64.ofNat (threeRegAlu .or x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec ||| y.toBitVec := by
  rw [row_or, bitwise_or _ _ x.toNat_lt_size y.toNat_lt_size]
  rw [ofNat_toNat_bv, bv_of_toNat, bv_of_toNat]

theorem row_xor_bv :
    (UInt64.ofNat (threeRegAlu .xor x.toNat y.toNat z.toNat)).toBitVec = x.toBitVec ^^^ y.toBitVec := by
  rw [row_xor, bitwise_xor _ _ x.toNat_lt_size y.toNat_lt_size]
  rw [ofNat_toNat_bv, bv_of_toNat, bv_of_toNat]

theorem row_andInv_bv :
    (UInt64.ofNat (threeRegAlu .andInv x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec &&& ~~~y.toBitVec := by
  rw [row_andInv, bitwise_andInv _ _ x.toNat_lt_size y.toNat_lt_size]
  rw [ofNat_toNat_bv, bv_of_toNat, bv_of_toNat]

theorem row_orInv_bv :
    (UInt64.ofNat (threeRegAlu .orInv x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec ||| ~~~y.toBitVec := by
  rw [row_orInv, bitwise_orInv _ _ x.toNat_lt_size y.toNat_lt_size]
  rw [ofNat_toNat_bv, bv_of_toNat, bv_of_toNat]

theorem row_xnor_bv :
    (UInt64.ofNat (threeRegAlu .xnor x.toNat y.toNat z.toNat)).toBitVec =
      ~~~(x.toBitVec ^^^ y.toBitVec) := by
  rw [row_xnor, bitwise_xnor _ _ x.toNat_lt_size y.toNat_lt_size]
  rw [ofNat_toNat_bv, bv_of_toNat, bv_of_toNat]

theorem row_shloL64_bv :
    (UInt64.ofNat (threeRegAlu .shloL64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec <<< (y.toNat % 64) := by
  rw [row_shloL64]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem row_shloR64_bv :
    (UInt64.ofNat (threeRegAlu .shloR64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec >>> (y.toNat % 64) := by
  rw [row_shloR64]; apply BitVec.eq_of_toNat_eq
  have : x.toNat / 2 ^ (y.toNat % 64) < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toNat_lt_size
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt this]

theorem row_rotL64_bv :
    (UInt64.ofNat (threeRegAlu .rotL64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec.rotateLeft (y.toNat % 64) := by
  rw [row_rotL64, rotl_eq _ _ x.toNat_lt_size, ofNat_toNat_bv, bv_of_toNat]

theorem row_rotR64_bv :
    (UInt64.ofNat (threeRegAlu .rotR64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec.rotateRight (y.toNat % 64) := by
  rw [row_rotR64, rotr_eq _ _ x.toNat_lt_size, ofNat_toNat_bv, bv_of_toNat]

theorem row_cmovIz_bv :
    (UInt64.ofNat (threeRegAlu .cmovIz x.toNat y.toNat z.toNat)).toBitVec =
      if y.toBitVec = 0 then x.toBitVec else z.toBitVec := by
  rw [row_cmovIz]
  by_cases h : y.toBitVec = 0
  · have : y.toNat = 0 := by simpa using congrArg BitVec.toNat h
    rw [if_pos h]; simp [this]
  · have : y.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [if_neg h]; simp [this]

theorem row_cmovNz_bv :
    (UInt64.ofNat (threeRegAlu .cmovNz x.toNat y.toNat z.toNat)).toBitVec =
      if y.toBitVec = 0 then z.toBitVec else x.toBitVec := by
  rw [row_cmovNz]
  by_cases h : y.toBitVec = 0
  · have : y.toNat = 0 := by simpa using congrArg BitVec.toNat h
    rw [if_pos h]; simp [this]
  · have : y.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [if_neg h]; simp [this]

theorem row_setLtU_bv :
    (UInt64.ofNat (threeRegAlu .setLtU x.toNat y.toNat z.toNat)).toBitVec =
      if x.toBitVec.ult y.toBitVec then 1 else 0 := by
  rw [row_setLtU]
  by_cases h : x.toNat < y.toNat
  · simp [h, BitVec.ult]
  · simp [h, BitVec.ult]

theorem toInt_eq_s64 (x : UInt64) : x.toBitVec.toInt = s64 x.toNat := by
  rw [s64_eq _ x.toNat_lt_size, BitVec.toInt_eq_toNat_bmod]; rfl

theorem row_setLtS_bv :
    (UInt64.ofNat (threeRegAlu .setLtS x.toNat y.toNat z.toNat)).toBitVec =
      if x.toBitVec.slt y.toBitVec then 1 else 0 := by
  rw [row_setLtS]
  simp only [BitVec.slt, toInt_eq_s64]
  by_cases h : s64 x.toNat < s64 y.toNat <;> simp [h]

theorem row_maxU_bv :
    (UInt64.ofNat (threeRegAlu .maxU x.toNat y.toNat z.toNat)).toBitVec =
      if x.toBitVec.ult y.toBitVec then y.toBitVec else x.toBitVec := by
  rw [row_maxU]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]; simp [BitVec.ult, h]
  · rw [Nat.max_eq_left (by omega)]; simp [BitVec.ult, h]

theorem row_minU_bv :
    (UInt64.ofNat (threeRegAlu .minU x.toNat y.toNat z.toNat)).toBitVec =
      if x.toBitVec.ult y.toBitVec then x.toBitVec else y.toBitVec := by
  rw [row_minU]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]; simp [BitVec.ult, h]
  · rw [Nat.min_eq_right (by omega)]; simp [BitVec.ult, h]

theorem row_max_bv :
    (UInt64.ofNat (threeRegAlu .max x.toNat y.toNat z.toNat)).toBitVec =
      if x.toBitVec.slt y.toBitVec then y.toBitVec else x.toBitVec := by
  rw [row_max]
  simp only [BitVec.slt, toInt_eq_s64]
  by_cases h : s64 x.toNat < s64 y.toNat
  · rw [max_eq_right (le_of_lt h), u64_s64 _ y.toNat_lt_size]; simp [h]
  · rw [max_eq_left (by omega), u64_s64 _ x.toNat_lt_size]; simp [h]

theorem row_min_bv :
    (UInt64.ofNat (threeRegAlu .min x.toNat y.toNat z.toNat)).toBitVec =
      if x.toBitVec.slt y.toBitVec then x.toBitVec else y.toBitVec := by
  rw [row_min]
  simp only [BitVec.slt, toInt_eq_s64]
  by_cases h : s64 x.toNat < s64 y.toNat
  · rw [min_eq_left (le_of_lt h), u64_s64 _ x.toNat_lt_size]; simp [h]
  · rw [min_eq_right (by omega), u64_s64 _ y.toNat_lt_size]; simp [h]

theorem row_sharR64_bv :
    (UInt64.ofNat (threeRegAlu .sharR64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec.sshiftRight (y.toNat % 64) := by
  rw [row_sharR64, u64_eq, floorShift_eq, ← toInt_eq_s64, ← BitVec.toInt_sshiftRight,
    toBitVec_ofNat]
  generalize x.toBitVec.sshiftRight (y.toNat % 64) = v
  have h := congrArg BitVec.toNat (BitVec.ofInt_toInt (x := v))
  rw [BitVec.toNat_ofInt] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  have : ((v.toInt % (2 ^ 64 : Nat)).toNat) < 2 ^ 64 := by
    have := Int.emod_lt_of_pos v.toInt (show (0 : Int) < (2 ^ 64 : Nat) by decide)
    have := Int.emod_nonneg v.toInt (show ((2 ^ 64 : Nat) : Int) ≠ 0 by decide)
    omega
  rw [Nat.mod_eq_of_lt (by simpa using this)]
  norm_cast

/-- `UInt64.ofNat (u64 z)` is `BitVec.ofInt 64 z`. -/
theorem ofNat_u64_bv (z : Int) : (UInt64.ofNat (u64 z)).toBitVec = BitVec.ofInt 64 z := by
  rw [u64_eq, toBitVec_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h1 := Int.emod_lt_of_pos z (show (0 : Int) < (2 ^ 64 : Nat) by decide)
  have h2 := Int.emod_nonneg z (show ((2 ^ 64 : Nat) : Int) ≠ 0 by decide)
  rw [Nat.mod_eq_of_lt (by push_cast at h1 h2 ⊢; omega)]
  norm_cast

theorem row_divU64_bv :
    (UInt64.ofNat (threeRegAlu .divU64 x.toNat y.toNat z.toNat)).toBitVec =
      if y.toBitVec = 0#64 then BitVec.allOnes 64 else x.toBitVec / y.toBitVec := by
  rw [row_divU64]
  by_cases h : y.toBitVec = 0#64
  · have : y.toNat = 0 := by simpa using congrArg BitVec.toNat h
    rw [if_pos this, if_pos h]; decide
  · have : y.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [if_neg this, if_neg h, toBitVec_ofNat]
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 18446744073709551616 := x.toNat_lt_size
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
    rfl

theorem row_remU64_bv :
    (UInt64.ofNat (threeRegAlu .remU64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec % y.toBitVec := by
  rw [row_remU64]
  by_cases h : y.toNat = 0
  · have : y.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    rw [if_pos h, this, BitVec.umod_zero]; simp
  · rw [if_neg h, toBitVec_ofNat]
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 18446744073709551616 := x.toNat_lt_size
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]
    rfl

theorem row_divS64_bv :
    (UInt64.ofNat (threeRegAlu .divS64 x.toNat y.toNat z.toNat)).toBitVec =
      if y.toBitVec = 0#64 then BitVec.allOnes 64 else x.toBitVec.sdiv y.toBitVec := by
  rw [row_divS64]
  by_cases h : y.toBitVec = 0#64
  · have : y.toNat = 0 := by simpa using congrArg BitVec.toNat h
    rw [if_pos this, if_pos h]; decide
  · have : y.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [if_neg this, if_neg h]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, toInt_eq_s64 x, toInt_eq_s64 y]
    split
    · rename_i hm
      rw [hm.1, hm.2, UInt64.ofNat_toNat, toInt_eq_s64 x, hm.1]; decide
    · rw [ofNat_u64_bv, BitVec.toInt_ofInt, divRtz_eq]

theorem smod_eq_tmod (a b : Int) : smod a b = a.tmod b := by
  by_cases hb : b = 0
  · subst hb; simp [smod]
  · exact smod_eq a b hb

theorem row_remS64_bv :
    (UInt64.ofNat (threeRegAlu .remS64 x.toNat y.toNat z.toNat)).toBitVec =
      x.toBitVec.srem y.toBitVec := by
  rw [row_remS64]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_eq_s64 x, toInt_eq_s64 y]
  split
  · rename_i hm
    rw [hm.1, hm.2]; decide
  · rw [ofNat_u64_bv, BitVec.toInt_ofInt, smod_eq_tmod, ← toInt_eq_s64 x, ← toInt_eq_s64 y,
      ← BitVec.toInt_srem]
    exact BitVec.toInt_bmod_cancel _

end three

/-! ## 32-bit rows: the result is sign-extended from bit 31 -/

/-- `sext 4 v` (GP's 𝒳₄) is `signExtend 64` of the low 32 bits. -/
theorem sext4_bv (v : Nat) :
    (UInt64.ofNat (sext 4 v)).toBitVec = BitVec.signExtend 64 (BitVec.ofNat 32 v) := by
  rw [toBitVec_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [sext]
  have h := Nat.mod_lt v (show 0 < 2 ^ 32 by decide)
  by_cases hm : 2 ^ 31 ≤ v % 2 ^ 32
  · simp only [hm, decide_true, ite_true]
    have : v % 2 ^ 32 / 2 ^ 31 = 1 := by omega
    norm_num [this]; try omega
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
    have : v % 2 ^ 32 / 2 ^ 31 = 0 := by omega
    norm_num [this]; try omega

section three32
variable (x y z : UInt64)

theorem row_add32_bv :
    (UInt64.ofNat (threeRegAlu .add32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 32 + y.toBitVec.setWidth 32) := by
  rw [row_add32, sext4_bv]; congr 1
  apply BitVec.eq_of_toNat_eq; simp

theorem row_sub32_bv :
    (UInt64.ofNat (threeRegAlu .sub32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 32 - y.toBitVec.setWidth 32) := by
  rw [row_sub32, sext4_bv]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem row_mul32_bv :
    (UInt64.ofNat (threeRegAlu .mul32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 32 * y.toBitVec.setWidth 32) := by
  rw [row_mul32, sext4_bv]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod]

theorem row_shloL32_bv :
    (UInt64.ofNat (threeRegAlu .shloL32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 32 <<< (y.toNat % 32)) := by
  rw [row_shloL32, sext4_bv]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_mod]

theorem row_shloR32_bv :
    (UInt64.ofNat (threeRegAlu .shloR32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 32 >>> (y.toNat % 32)) := by
  rw [row_shloR32, sext4_bv]; congr 1
  apply BitVec.eq_of_toNat_eq
  have : x.toNat % 4294967296 / 2 ^ (y.toNat % 32) < 4294967296 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt this]

theorem row_rotL32_bv :
    (UInt64.ofNat (threeRegAlu .rotL32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 ((x.toBitVec.setWidth 32).rotateLeft (y.toNat % 32)) := by
  rw [row_rotL32, sext4_bv, rotl32_eq]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_mod_cancel]
  congr 2

theorem row_rotR32_bv :
    (UInt64.ofNat (threeRegAlu .rotR32 x.toNat y.toNat z.toNat)).toBitVec =
      BitVec.signExtend 64 ((x.toBitVec.setWidth 32).rotateRight (y.toNat % 32)) := by
  rw [row_rotR32, sext4_bv, rotr32_eq]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_mod_cancel]
  congr 2

end three32

/-! ## Two-register rows (§A.5.9) -/

section two
variable (x : UInt64)

theorem row_moveReg_bv : (UInt64.ofNat (twoRegAlu .moveReg x.toNat)).toBitVec = x.toBitVec := by
  rw [row_moveReg]; simp

theorem row_zeroExtend16_bv :
    (UInt64.ofNat (twoRegAlu .zeroExtend16 x.toNat)).toBitVec = x.toBitVec &&& 0xFFFF#64 := by
  rw [row_zeroExtend16, toBitVec_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xFFFF#64).toNat = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

theorem row_signExtend8_bv :
    (UInt64.ofNat (twoRegAlu .signExtend8 x.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 8) := by
  rw [row_signExtend8, ofNat_u64_bv]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_setWidth]
  simp only [signed, UInt64.toNat_toBitVec]
  have h1 := Nat.mod_lt x.toNat (show 0 < 2 ^ 8 by decide)
  norm_num at h1 ⊢
  split <;> split <;> (rw [Int.bmod_eq_of_le] <;> omega)

theorem row_signExtend16_bv :
    (UInt64.ofNat (twoRegAlu .signExtend16 x.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth 16) := by
  rw [row_signExtend16, ofNat_u64_bv]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_setWidth]
  simp only [signed, UInt64.toNat_toBitVec]
  have h1 := Nat.mod_lt x.toNat (show 0 < 2 ^ 16 by decide)
  norm_num at h1 ⊢
  split <;> split <;> (rw [Int.bmod_eq_of_le] <;> omega)

end two

end Spec.Pvm
