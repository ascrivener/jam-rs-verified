import RecompArm64.Step
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-!
# The instructions the templates emit, and what one LNSym step of each does

Builders give LNSym's decoded form (`ArmInst`) of each instruction; the encoder child's theorem
connects them to bytes. Each `exec_*` lemma characterises `exec_inst` on one form as a
`RegWrite` (one register written) or a `FlagWrite` (flags only). Kernel-only: the flag facts
(`cmp_z`, `cmp_c`) are reproved here instead of using LNSym's `bv_decide` lemmas.
-/

namespace Recomp.Arm64

/-! ## Builders -/

/-- `ADD Xd, Xn, Xm` (shifted register, LSL #0, 64-bit, no flags). -/
def addReg (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- `SUB Xd, Xn, Xm` (shifted register, LSL #0, 64-bit, no flags). -/
def subReg (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 1#1, op := 1#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- The logical shifted-register group, LSL #0, 64-bit: `opc`/`N` select AND, BIC, ORR, ORN,
    EOR, EON. -/
def logReg (opc : BitVec 2) (N : BitVec 1) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Logical_shifted_reg
    { sf := 1#1, opc := opc, shift := 0#2, N := N, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- `MADD Xd, Xn, Xm, Xa` (64-bit): `Xa + Xn·Xm`. With `Xa = XZR` this is `MUL`. -/
def madd (d n m a : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_three_source
    { sf := 1#1, op54 := 0#2, op31 := 0#3, Rm := m, o0 := 0#1, Ra := a, Rn := n, Rd := d })

/-- `LSLV`/`LSRV`/`ASRV`/`RORV Xd, Xn, Xm` (64-bit), by `opcode`. -/
def shiftV (opcode : BitVec 6) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_two_source { sf := 1#1, S := 0#1, Rm := m, opcode := opcode, Rn := n, Rd := d })

/-- The zero register as a source. -/
def xzr : BitVec 5 := 31#5

/-- `CMP Xn, Xm` = `SUBS XZR, Xn, Xm` (shifted register, LSL #0, 64-bit). -/
def cmpReg (n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 1#1, op := 1#1, S := 1#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := 31#5 })

/-- `CSEL Xd, Xn, Xm, cond` (64-bit). -/
def csel (d n m : BitVec 5) (cond : BitVec 4) : ArmInst :=
  .DPR (.Conditional_select
    { sf := 1#1, op := 0#1, S := 0#1, Rm := m, cond := cond, op2 := 0#2, Rn := n, Rd := d })


/-- `UDIV`/`SDIV Xd, Xn, Xm` (64-bit): opcode 000010 / 000011. -/
def divOpcode (sgn : Bool) : BitVec 6 := if sgn then 0b000011#6 else 0b000010#6

def divReg (sgn : Bool) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_two_source
    { sf := 1#1, S := 0#1, Rm := m, opcode := divOpcode sgn, Rn := n, Rd := d })

/-- `MSUB Xd, Xn, Xm, Xa` (64-bit): `Xa − Xn·Xm`. -/
def msub (d n m a : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_three_source
    { sf := 1#1, op54 := 0#2, op31 := 0#3, Rm := m, o0 := 1#1, Ra := a, Rn := n, Rd := d })

/-- `CSINV Xd, Xn, Xm, cond` (64-bit). -/
def csinv (d n m : BitVec 5) (cond : BitVec 4) : ArmInst :=
  .DPR (.Conditional_select
    { sf := 1#1, op := 1#1, S := 0#1, Rm := m, cond := cond, op2 := 0#2, Rn := n, Rd := d })

/-! ## Register-writing steps -/

theorem exec_subReg (s : ArmState) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (subReg d n m) s) d (read_gpr 64 n s - read_gpr 64 m s) := by
  have : exec_inst (subReg d n m) s = regStep s d (read_gpr 64 n s - read_gpr 64 m s) := by
    simp only [subReg, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, fst_AddWithCarry_eq_sub_neg, regStep]
  rw [this]; exact regWrite_regStep _ _ _

theorem exec_logReg (s : ArmState) (opc : BitVec 2) (N : BitVec 1) (d n m : BitVec 5)
    (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) (hopc : opc = 0#2 ∨ opc = 1#2 ∨ opc = 2#2) (hN : N = 0#1 ∨ N = 1#1) :
    RegWrite s (exec_inst (logReg opc N d n m) s) d
      (DPR.exec_logical_shifted_reg_op (DPR.decode_op opc N) (read_gpr 64 n s) (read_gpr 64 m s)).1 := by
  have : exec_inst (logReg opc N d n m) s = regStep s d
      (DPR.exec_logical_shifted_reg_op (DPR.decode_op opc N) (read_gpr 64 n s) (read_gpr 64 m s)).1 := by
    rcases hopc with rfl | rfl | rfl <;> rcases hN with rfl | rfl <;>
    simp [logReg, exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op,
      DPR.exec_logical_shifted_reg_op, read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift,
      shift_reg, regStep]
  rw [this]; exact regWrite_regStep _ _ _

theorem exec_madd (s : ArmState) (d n m a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (madd d n m a) s) d (read_gpr_zr 64 a s + read_gpr 64 n s * read_gpr 64 m s) := by
  have : exec_inst (madd d n m a) s = write_pc (read_pc (write_gpr 64 d (read_gpr_zr 64 a s + read_gpr 64 n s * read_gpr 64 m s) s) + 4#64) (write_gpr 64 d (read_gpr_zr 64 a s + read_gpr 64 n s * read_gpr 64 m s) s) := by
    simp only [madd, exec_inst, DPR.exec_data_processing_three_source]
    simp [DPR.exec_data_processing_madd, read_gpr_zr, write_gpr_zr, hd, hn, hm]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem amount_toNat (y : BitVec 64) : (BitVec.ofInt 6 (y.toInt % (64 : Nat))).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_ofInt]
  rw [BitVec.toInt_eq_toNat_cond]
  have := y.isLt
  split <;> omega

theorem exec_shiftV (s : ArmState) (opcode : BitVec 6) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hop : opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨ opcode = 0b001011#6) :
    RegWrite s (exec_inst (shiftV opcode d n m) s) d
      (shift_reg (read_gpr 64 n s) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 ((read_gpr 64 m s).toInt % (64 : Nat)))) := by
  have : exec_inst (shiftV opcode d n m) s = write_pc (read_pc (write_gpr 64 d (shift_reg (read_gpr 64 n s) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 ((read_gpr 64 m s).toInt % (64 : Nat)))) s) + 4#64) (write_gpr 64 d (shift_reg (read_gpr 64 n s) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 ((read_gpr 64 m s).toInt % (64 : Nat)))) s) := by
    rcases hop with rfl | rfl | rfl | rfl <;>
    simp [shiftV, exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift, read_gpr_zr, write_gpr_zr, hd, hn, hm]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_addReg (s : ArmState) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (addReg d n m) s = regStep s d (read_gpr 64 n s + read_gpr 64 m s) := by
  simp only [addReg, exec_inst, DPR.exec_add_sub_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, fst_AddWithCarry_eq_add, regStep]


/-- A one-instruction body that writes `u` to φ_d's register. -/
theorem regMap_ne_31 (k : PVM.RegIdx) : regMap k ≠ 31#5 := regMap_ne_of_ge (by decide)

theorem read_gpr_zr_regMap (s : ArmState) (k : PVM.RegIdx) :
    read_gpr_zr 64 (regMap k) s = read_gpr 64 (regMap k) s := by
  simp [read_gpr_zr, regMap_ne_31 k]

/-- `MOVZ X13, #1`. -/
theorem exec_movz_one (s : ArmState) :
    RegWrite s (exec_inst (movz scratch0 0 1#16) s) scratch0 1#64 := by
  have h := exec_movz s scratch0 (by decide) 0 1#16
  have hv : BitVec.partInstall ((0 : BitVec 2) ++ 0b0000#4).toNat 16 1#16 0#64 = 1#64 := by decide
  rw [hv] at h
  rw [h]
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

theorem flag_movz (s : ArmState) (d : BitVec 5) (hd : d ≠ 31#5) (hw : BitVec 2) (v : BitVec 16)
    (f : PFlag) : read_flag f (exec_inst (movz d hw v) s) = read_flag f s := by
  rw [exec_movz s d hd hw v]; simp only [read_flag, write_pc, write_gpr]
  rw [r_of_w_different (by simp), r_of_w_different (by simp)]

theorem flag_regWrite {s s' : ArmState} {r : BitVec 5} {v : BitVec 64} (h : RegWrite s s' r v)
    (f : PFlag) (hs : s' = write_pc (read_pc s + 4#64) (write_gpr 64 r v s) ∨
      s' = write_gpr 64 r v (write_pc (read_pc s + 4#64) s)) : read_flag f s' = read_flag f s := by
  rcases hs with rfl | rfl <;> simp only [read_flag, write_pc, write_gpr] <;>
    rw [r_of_w_different (by simp), r_of_w_different (by simp)]



theorem exec_negReg (s : ArmState) (d m : BitVec 5) (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (subReg d xzr m) s) d (0#64 - read_gpr 64 m s) := by
  have : exec_inst (subReg d xzr m) s = regStep s d (0#64 - read_gpr 64 m s) := by
    simp only [subReg, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, hd, hm, xzr, decode_shift, shift_reg, fst_AddWithCarry_eq_sub_neg, regStep]
  rw [this]; exact regWrite_regStep _ _ _

theorem rotateRight_neg (x y : BitVec 64) :
    x.rotateRight ((0#64 - y).toNat % 64) = x.rotateLeft (y.toNat % 64) := by
  have hy := y.isLt
  have e : (0#64 - y).toNat % 64 = (64 - y.toNat % 64) % 64 := by
    simp; omega
  rw [e]
  generalize hn : y.toNat % 64 = n
  have hn64 : n < 64 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, Nat.mod_mod, Nat.mod_eq_of_lt hn64]
  by_cases h0 : n = 0
  · subst h0; simp [hi]
  · rw [Nat.mod_eq_of_lt (show 64 - n < 64 by omega)]
    by_cases h1 : i < n
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]
      rw [show 64 - (64 - n) = n by omega]

/-! ## Division -/

theorem exec_divReg (s : ArmState) (sgn : Bool) (d n m : BitVec 5) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (divReg sgn d n m) s) d
      (if sgn then (read_gpr 64 n s).sdiv (read_gpr 64 m s)
       else (read_gpr 64 n s).udiv (read_gpr 64 m s)) := by
  have : exec_inst (divReg sgn d n m) s = write_pc (read_pc (write_gpr 64 d
      (if sgn then (read_gpr 64 n s).sdiv (read_gpr 64 m s)
       else (read_gpr 64 n s).udiv (read_gpr 64 m s)) s) + 4#64) (write_gpr 64 d
      (if sgn then (read_gpr 64 n s).sdiv (read_gpr 64 m s)
       else (read_gpr 64 n s).udiv (read_gpr 64 m s)) s) := by
    cases sgn <;>
    simp [divReg, divOpcode, exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_div,
      read_gpr_zr, write_gpr_zr, hd, hn, hm]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_msub (s : ArmState) (d n m a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) (ha : a ≠ 31#5) :
    RegWrite s (exec_inst (msub d n m a) s) d
      (read_gpr 64 a s - read_gpr 64 n s * read_gpr 64 m s) := by
  have : exec_inst (msub d n m a) s = write_pc (read_pc (write_gpr 64 d
      (read_gpr 64 a s - read_gpr 64 n s * read_gpr 64 m s) s) + 4#64)
      (write_gpr 64 d (read_gpr 64 a s - read_gpr 64 n s * read_gpr 64 m s) s) := by
    simp [msub, exec_inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_msub,
      read_gpr_zr, write_gpr_zr, hd, hn, hm, ha]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_csinv (s : ArmState) (d n m : BitVec 5) (cond : BitVec 4) (hd : d ≠ 31#5) :
    RegWrite s (exec_inst (csinv d n m cond) s) d
      (if ConditionHolds cond s then read_gpr_zr 64 n s else ~~~read_gpr_zr 64 m s) := by
  have : exec_inst (csinv d n m cond) s = write_gpr 64 d
      (if ConditionHolds cond s then read_gpr_zr 64 n s else ~~~read_gpr_zr 64 m s)
      (write_pc (read_pc s + 4#64) s) := by
    simp only [csinv, exec_inst, DPR.exec_conditional_select]
    simp [write_gpr_zr, hd, BitVec.lsb]
    rfl
  rw [this]; exact regWrite_regStep _ _ _

theorem sub_udiv_mul (a b : BitVec 64) : a - a / b * b = a % b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hle : a.toNat / b.toNat * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
    Nat.mod_eq_of_lt (show a.toNat / b.toNat * b.toNat < 2 ^ 64 by omega)]
  have := Nat.div_add_mod a.toNat b.toNat
  rw [Nat.mul_comm] at this
  omega

theorem sub_sdiv_mul (a b : BitVec 64) : a - a.sdiv b * b = a.srem b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv, BitVec.toInt_srem]
  rw [Int.sub_bmod_bmod,
    ← Int.sub_bmod_bmod (x := a.toInt) (y := (a.toInt.tdiv b.toInt).bmod (2 ^ 64) * b.toInt),
    Int.bmod_mul_bmod, Int.sub_bmod_bmod]
  have hq := Int.tmod_add_tdiv_mul a.toInt b.toInt
  rw [show a.toInt - a.toInt.tdiv b.toInt * b.toInt = a.toInt.tmod b.toInt by omega,
    ← BitVec.toInt_srem]
  exact BitVec.toInt_bmod_cancel _

/-! ## 32-bit forms and sign extension -/

theorem sext_via_shifts (v : BitVec 64) :
    (v <<< 32).sshiftRight 32 = BitVec.signExtend 64 (v.setWidth 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  by_cases h : i < 32
  · simp [hi, h, BitVec.getLsbD_shiftLeft, show 32 + i < 64 by omega, show ¬ 64 ≤ i by omega,
      show 32 + i - 32 = i by omega]
  · simp [hi, h, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last, show ¬ 64 ≤ i by omega,
      show ¬ 32 + i < 64 by omega, BitVec.getMsbD]

/-- `MOVZ X14, #32`. -/
theorem exec_movz_32 (s : ArmState) :
    RegWrite s (exec_inst (movz scratch1 0 32#16) s) scratch1 32#64 := by
  have h := exec_movz s scratch1 (by decide) 0 32#16
  have hv : BitVec.partInstall ((0 : BitVec 2) ++ 0b0000#4).toNat 16 32#16 0#64 = 32#64 := by decide
  rw [hv] at h
  rw [h]
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

theorem read_gpr32 (s : ArmState) (n : BitVec 5) : read_gpr 32 n s = (read_gpr 64 n s).setWidth 32 := by
  simp [read_gpr]

def shiftVW (opcode : BitVec 6) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_two_source { sf := 0#1, S := 0#1, Rm := m, opcode := opcode, Rn := n, Rd := d })

theorem amount32_toNat (y : BitVec 32) :
    (BitVec.ofInt 6 (y.toInt % (32 : Nat))).toNat = y.toNat % 32 := by
  rw [BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
  have := y.isLt
  split <;> omega

theorem exec_shiftVW (s : ArmState) (opcode : BitVec 6) (d n m : BitVec 5) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hop : opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨ opcode = 0b001011#6) :
    RegWrite s (exec_inst (shiftVW opcode d n m) s) d
      (BitVec.setWidth 64 (shift_reg ((read_gpr 64 n s).setWidth 32) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 (((read_gpr 64 m s).setWidth 32).toInt % (32 : Nat))))) := by
  have : exec_inst (shiftVW opcode d n m) s = write_pc (read_pc (write_gpr 64 d
      (BitVec.setWidth 64 (shift_reg ((read_gpr 64 n s).setWidth 32) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 (((read_gpr 64 m s).setWidth 32).toInt % (32 : Nat))))) s) + 4#64)
      (write_gpr 64 d (BitVec.setWidth 64 (shift_reg ((read_gpr 64 n s).setWidth 32)
        (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 (((read_gpr 64 m s).setWidth 32).toInt % (32 : Nat))))) s) := by
    rcases hop with rfl | rfl | rfl | rfl <;>
    simp [shiftVW, exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift,
      read_gpr_zr, write_gpr_zr, hd, hn, hm, write_gpr, read_gpr32]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem setWidth_setWidth_32 (r : BitVec 32) : (BitVec.setWidth 64 r).setWidth 32 = r := by
  apply BitVec.eq_of_toNat_eq; simp

theorem sext_via_shifts_w (v : BitVec 64) (w : Nat) (hw : 0 < w) (hw64 : w ≤ 64) :
    (v <<< (64 - w)).sshiftRight (64 - w) = BitVec.signExtend 64 (v.setWidth w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  by_cases h : i < w
  · simp [hi, h, BitVec.getLsbD_shiftLeft, show 64 - w + i < 64 by omega, show ¬ 64 ≤ i by omega,
      show 64 - w + i - (64 - w) = i by omega, show ¬ 64 - w + i < 64 - w by omega,
      BitVec.getLsbD_setWidth]
  · simp [hi, h, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last, show ¬ 64 ≤ i by omega,
      show ¬ 64 - w + i < 64 by omega, show ¬ 63 < 64 - w by omega, BitVec.getLsbD_setWidth,
      show w - 1 < w by omega, show w - 1 < 64 by omega]
    congr 1; omega

theorem exec_movReg (s : ArmState) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    RegWrite s (exec_inst (logReg 1 0 d xzr n) s) d (read_gpr 64 n s) := by
  have : exec_inst (logReg 1 0 d xzr n) s = regStep s d (read_gpr 64 n s) := by
    simp [logReg, exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op,
      DPR.exec_logical_shifted_reg_op, read_gpr_zr, write_gpr_zr, hd, hn, xzr, decode_shift,
      shift_reg, regStep]
  rw [this]; exact regWrite_regStep _ _ _

theorem movz_val (k : BitVec 16) :
    BitVec.partInstall ((0 : BitVec 2) ++ 0b0000#4).toNat 16 k 0#64 = k.setWidth 64 := by
  have : ((0 : BitVec 2) ++ 0b0000#4).toNat = 0 := by decide
  rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  simp [hi]

/-- `MOVZ Xr, #k` into a register. -/
theorem exec_movz0 (s : ArmState) (r : BitVec 5) (hr : r ≠ 31#5) (k : BitVec 16) :
    RegWrite s (exec_inst (movz r 0 k) s) r (k.setWidth 64) := by
  have h := exec_movz s r hr 0 k
  rw [movz_val] at h
  rw [h]
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

/-! ## Flags -/

/-- `s'` is `s` with the flags set from `p` and the pc advanced by 4; registers, memory, code
    and error field unchanged. -/
def FlagWrite (s s' : ArmState) (p : PState) : Prop :=
  Frame s s' ∧ read_pc s' = read_pc s + 4#64 ∧ (∀ q, read_gpr 64 q s' = read_gpr 64 q s) ∧
    read_flag .N s' = p.n ∧ read_flag .Z s' = p.z ∧ read_flag .C s' = p.c ∧ read_flag .V s' = p.v

theorem flagWrite_of (s : ArmState) (p : PState) :
    FlagWrite s (write_pstate p (write_pc (read_pc s + 4#64) s)) p := by
  refine ⟨?_, ?_, fun q => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [write_pstate]
    exact (Frame.write_pc _ _).trans ((Frame.w (by simp) _).trans ((Frame.w (by simp) _).trans
      ((Frame.w (by simp) _).trans (Frame.w (by simp) _))))
  · simp only [write_pstate, read_pc]
    rw [r_of_w_different (by simp), r_of_w_different (by simp), r_of_w_different (by simp),
      r_of_w_different (by simp)]
    exact read_pc_write_pc _ _
  · simp only [write_pstate, read_gpr]
    rw [r_of_w_different (by simp), r_of_w_different (by simp), r_of_w_different (by simp),
      r_of_w_different (by simp)]
    exact read_gpr_write_pc _ _ _
  · simp only [write_pstate, read_flag]
    rw [r_of_w_different (by simp), r_of_w_different (by simp), r_of_w_different (by simp),
      r_of_w_same]
  · simp only [write_pstate, read_flag]
    rw [r_of_w_different (by simp), r_of_w_different (by simp), r_of_w_same]
  · simp only [write_pstate, read_flag]
    rw [r_of_w_different (by simp), r_of_w_same]
  · simp only [write_pstate, read_flag, r_of_w_same]

theorem exec_cmpReg (s : ArmState) (n m : BitVec 5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    FlagWrite s (exec_inst (cmpReg n m) s)
      (AddWithCarry (read_gpr 64 n s) (~~~(read_gpr 64 m s)) 1#1).2 := by
  have : exec_inst (cmpReg n m) s = write_pstate
      (AddWithCarry (read_gpr 64 n s) (~~~(read_gpr 64 m s)) 1#1).2
      (write_pc (read_pc s + 4#64) s) := by
    simp only [cmpReg, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, hn, hm, decode_shift, shift_reg]
  rw [this]; exact flagWrite_of _ _

theorem exec_csel (s : ArmState) (d n m : BitVec 5) (cond : BitVec 4) (hd : d ≠ 31#5) :
    RegWrite s (exec_inst (csel d n m cond) s) d
      (if ConditionHolds cond s then read_gpr_zr 64 n s else read_gpr_zr 64 m s) := by
  have : exec_inst (csel d n m cond) s = write_gpr 64 d
      (if ConditionHolds cond s then read_gpr_zr 64 n s else read_gpr_zr 64 m s)
      (write_pc (read_pc s + 4#64) s) := by
    simp only [csel, exec_inst, DPR.exec_conditional_select]
    simp [write_gpr_zr, hd]
  rw [this]; exact regWrite_regStep _ _ _

/-! Flags after `CMP x, y`. -/
theorem cmp_result (x y : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 65 x + BitVec.setWidth 65 (~~~y) + 1#65) =
      x - y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

theorem sw1 : BitVec.setWidth 65 1#1 = 1#65 := by decide

theorem cmp_z (x y : BitVec 64) : (AddWithCarry x (~~~y) 1#1).2.z = if x = y then 1#1 else 0#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd]
  simp only [sw1, cmp_result]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ BitVec.zero 64 := by
      intro e; apply h
      have := congrArg (· + y) e
      simp only [BitVec.sub_add_cancel] at this
      simpa using this
    simp only [h, ite_false]
    rw [if_neg this]

theorem cmp_c (x y : BitVec 64) : (AddWithCarry x (~~~y) 1#1).2.c = if x.ult y then 0#1 else 1#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd]
  simp only [sw1, cmp_result]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat < y.toNat
  · have e : BitVec.setWidth 65 (x - y) =
        BitVec.setWidth 65 x + BitVec.setWidth 65 (~~~y) + 1#65 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
        BitVec.toNat_ofNat]
      omega
    simp [e, BitVec.ult, h]
  · have e : BitVec.setWidth 65 (x - y) ≠
        BitVec.setWidth 65 x + BitVec.setWidth 65 (~~~y) + 1#65 := by
      intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
        BitVec.toNat_ofNat] at this
      omega
    simp [e, BitVec.ult, h]

theorem exec_cmpZero (s : ArmState) (n : BitVec 5) (hn : n ≠ 31#5) :
    FlagWrite s (exec_inst (cmpReg n xzr) s) (AddWithCarry (read_gpr 64 n s) (~~~0#64) 1#1).2 := by
  have : exec_inst (cmpReg n xzr) s = write_pstate
      (AddWithCarry (read_gpr 64 n s) (~~~0#64) 1#1).2 (write_pc (read_pc s + 4#64) s) := by
    simp only [cmpReg, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, hn, xzr, decode_shift, shift_reg]
  rw [this]; exact flagWrite_of _ _

theorem cond_eq (s : ArmState) : ConditionHolds 0b0000#4 s = decide (read_flag .Z s = 1#1) := by
  simp [ConditionHolds]
theorem cond_ne (s : ArmState) : ConditionHolds 0b0001#4 s = !decide (read_flag .Z s = 1#1) := by
  have : (1#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]
theorem cond_cc (s : ArmState) : ConditionHolds 0b0011#4 s = !decide (read_flag .C s = 1#1) := by
  have : (3#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]


/-! ## Signed comparison: N and V after `CMP` -/


theorem not_toInt (y : BitVec 64) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_not, BitVec.toInt_eq_toNat_cond y, Int.bmod_def]
  have := y.isLt
  split <;> split <;> omega

theorem cmp_v_zero (x y : BitVec 64) :
    (BitVec.signExtend 65 (x - y) = BitVec.signExtend 65 x + BitVec.signExtend 65 (~~~y) + 1#65) ↔
      Int.bmod (x.toInt - y.toInt) (2 ^ 64) = x.toInt - y.toInt := by
  rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_add,
    BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_one (by omega), not_toInt,
    BitVec.toInt_sub]
  have h1 := BitVec.toInt_lt (x := x); have h2 := BitVec.le_toInt x
  have h3 := BitVec.toInt_lt (x := y); have h4 := BitVec.le_toInt y
  simp only [Int.bmod_def] at *
  norm_num at *
  constructor <;> intro h <;> split_ifs at * <;> omega

theorem sign_bit (v : BitVec 64) :
    BitVec.extractLsb' (64 - 1) 1 v = if v.toInt < 0 then 1#1 else 0#1 := by
  have := v.isLt
  have hn := BitVec.toInt_neg_iff (x := v)
  rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  by_cases h : v.toInt < 0
  · rw [if_pos h]; have := hn.1 h; simp; omega
  · rw [if_neg h]; have : ¬ _ := fun e => h (hn.2 e); simp; omega

theorem cmp_nv (x y : BitVec 64) :
    ((AddWithCarry x (~~~y) 1#1).2.n = (AddWithCarry x (~~~y) 1#1).2.v) ↔ ¬ x.slt y := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd, sw1,
    cmp_result, BitVec.lsb, sign_bit, BitVec.toInt_sub]
  have hv := cmp_v_zero x y
  have h1 := BitVec.toInt_lt (x := x); have h2 := BitVec.le_toInt x
  have h3 := BitVec.toInt_lt (x := y); have h4 := BitVec.le_toInt y
  simp only [BitVec.slt, decide_eq_true_eq]
  by_cases hc : BitVec.signExtend 65 (x - y) =
      BitVec.signExtend 65 x + BitVec.signExtend 65 (~~~y) + 1#65
  · rw [if_pos hc]; have := hv.1 hc
    simp only [Int.bmod_def] at *; norm_num at *
    split_ifs at * <;> omega
  · rw [if_neg hc]; have : ¬ _ := fun h => hc (hv.2 h)
    simp only [Int.bmod_def] at *; norm_num at *
    split_ifs at * <;> omega

theorem cond_cs (s : ArmState) : ConditionHolds 0b0010#4 s = decide (read_flag .C s = 1#1) := by
  have : (2#4 : BitVec 4).lsb 0 = 0#1 := by decide
  simp [ConditionHolds, this]
theorem cond_ge (s : ArmState) : ConditionHolds 0b1010#4 s =
    decide (read_flag .N s = read_flag .V s) := by
  have : (10#4 : BitVec 4).lsb 0 = 0#1 := by decide
  simp [ConditionHolds, this]
theorem cond_lt (s : ArmState) : ConditionHolds 0b1011#4 s =
    !decide (read_flag .N s = read_flag .V s) := by
  have : (11#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]

/-- The flags of `s` are those of `CMP x, y`. -/
def CmpFlags (s : ArmState) (x y : BitVec 64) : Prop :=
  read_flag .N s = (AddWithCarry x (~~~y) 1#1).2.n ∧ read_flag .Z s = (AddWithCarry x (~~~y) 1#1).2.z ∧
  read_flag .C s = (AddWithCarry x (~~~y) 1#1).2.c ∧ read_flag .V s = (AddWithCarry x (~~~y) 1#1).2.v

theorem cmpFlags_ult {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    decide (read_flag .C s = 1#1) = !x.ult y := by
  rw [h.2.2.1, cmp_c]; by_cases hu : x.ult y <;> simp [hu]

theorem cmpFlags_slt {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    decide (read_flag .N s = read_flag .V s) = !x.slt y := by
  rw [h.1, h.2.2.2]
  by_cases hs : x.slt y
  · simp only [hs, Bool.not_true, decide_eq_false_iff_not]; exact fun e => (cmp_nv x y).1 e hs
  · simp only [hs, Bool.not_false, decide_eq_true_eq]; exact (cmp_nv x y).2 (by simp [hs])


/-! ## High multiply, count leading zeros, bit reverse -/

/-- `SMULH`/`UMULH Xd, Xn, Xm`: the high 64 bits of the 128-bit product. -/
def mulh (sgn : Bool) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_three_source
    { sf := 1#1, op54 := 0#2, op31 := if sgn then 0b010#3 else 0b110#3, Rm := m, o0 := 0#1,
      Ra := 31#5, Rn := n, Rd := d })

/-- `CLZ` (`sf = 1`: 64-bit, `sf = 0`: 32-bit). -/
def clzI (sf : BitVec 1) (d n : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_one_source
    { sf := sf, S := 0#1, opcode2 := 0#5, opcode := 0b000100#6, Rn := n, Rd := d })

/-- `RBIT` (`sf = 1`: 64-bit, `sf = 0`: 32-bit). -/
def rbitI (sf : BitVec 1) (d n : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_one_source
    { sf := sf, S := 0#1, opcode2 := 0#5, opcode := 0#6, Rn := n, Rd := d })

theorem exec_mulh (s : ArmState) (sgn : Bool) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (mulh sgn d n m) s) d
      (if sgn then ((read_gpr 64 n s).signExtend 128 * (read_gpr 64 m s).signExtend 128).extractLsb' 64 64
       else ((read_gpr 64 n s).zeroExtend 128 * (read_gpr 64 m s).zeroExtend 128).extractLsb' 64 64) := by
  have : exec_inst (mulh sgn d n m) s = write_pc (read_pc (write_gpr 64 d
      (if sgn then ((read_gpr 64 n s).signExtend 128 * (read_gpr 64 m s).signExtend 128).extractLsb' 64 64
       else ((read_gpr 64 n s).zeroExtend 128 * (read_gpr 64 m s).zeroExtend 128).extractLsb' 64 64) s) + 4#64)
      (write_gpr 64 d
      (if sgn then ((read_gpr 64 n s).signExtend 128 * (read_gpr 64 m s).signExtend 128).extractLsb' 64 64
       else ((read_gpr 64 n s).zeroExtend 128 * (read_gpr 64 m s).zeroExtend 128).extractLsb' 64 64) s) := by
    cases sgn <;>
    simp [mulh, exec_inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_mulh,
      read_gpr_zr, write_gpr_zr, hd, hn, hm]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_clz64 (s : ArmState) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    RegWrite s (exec_inst (clzI 1#1 d n) s) d (read_gpr 64 n s).clz := by
  have : exec_inst (clzI 1#1 d n) s = write_pc (read_pc (write_gpr 64 d (read_gpr 64 n s).clz s) + 4#64)
      (write_gpr 64 d (read_gpr 64 n s).clz s) := by
    simp [clzI, exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_clz,
      read_gpr_zr, write_gpr_zr, hd, hn]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_clz32 (s : ArmState) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    RegWrite s (exec_inst (clzI 0#1 d n) s) d (((read_gpr 64 n s).setWidth 32).clz.setWidth 64) := by
  have : exec_inst (clzI 0#1 d n) s = write_pc (read_pc (write_gpr 64 d
      (((read_gpr 64 n s).setWidth 32).clz.setWidth 64) s) + 4#64)
      (write_gpr 64 d (((read_gpr 64 n s).setWidth 32).clz.setWidth 64) s) := by
    simp [clzI, exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_clz,
      read_gpr_zr, write_gpr_zr, hd, hn, write_gpr, read_gpr32]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_rbit64 (s : ArmState) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    RegWrite s (exec_inst (rbitI 1#1 d n) s) d (read_gpr 64 n s).reverse := by
  have : exec_inst (rbitI 1#1 d n) s = write_pc (read_pc (write_gpr 64 d (read_gpr 64 n s).reverse s) + 4#64)
      (write_gpr 64 d (read_gpr 64 n s).reverse s) := by
    simp [rbitI, exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rbit,
      read_gpr_zr, write_gpr_zr, hd, hn]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_rbit32 (s : ArmState) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    RegWrite s (exec_inst (rbitI 0#1 d n) s) d (((read_gpr 64 n s).setWidth 32).reverse.setWidth 64) := by
  have : exec_inst (rbitI 0#1 d n) s = write_pc (read_pc (write_gpr 64 d
      (((read_gpr 64 n s).setWidth 32).reverse.setWidth 64) s) + 4#64)
      (write_gpr 64 d (((read_gpr 64 n s).setWidth 32).reverse.setWidth 64) s) := by
    simp [rbitI, exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rbit,
      read_gpr_zr, write_gpr_zr, hd, hn, write_gpr, read_gpr32]
  rw [this]; exact regWrite_gpr_pc _ _ _


/-! ## 32-bit divide and multiply-subtract -/

/-- `UDIV`/`SDIV Wd, Wn, Wm` (32-bit). -/
def divRegW (sgn : Bool) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_two_source
    { sf := 0#1, S := 0#1, Rm := m, opcode := divOpcode sgn, Rn := n, Rd := d })

/-- `MSUB Wd, Wn, Wm, Wa` (32-bit): `Wa − Wn·Wm`. -/
def msubW (d n m a : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_three_source
    { sf := 0#1, op54 := 0#2, op31 := 0#3, Rm := m, o0 := 1#1, Ra := a, Rn := n, Rd := d })

theorem exec_divRegW (s : ArmState) (sgn : Bool) (d n m : BitVec 5) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (divRegW sgn d n m) s) d
      (BitVec.setWidth 64 (if sgn then ((read_gpr 64 n s).setWidth 32).sdiv ((read_gpr 64 m s).setWidth 32)
       else ((read_gpr 64 n s).setWidth 32).udiv ((read_gpr 64 m s).setWidth 32))) := by
  have : exec_inst (divRegW sgn d n m) s = write_pc (read_pc (write_gpr 64 d
      (BitVec.setWidth 64 (if sgn then ((read_gpr 64 n s).setWidth 32).sdiv ((read_gpr 64 m s).setWidth 32)
       else ((read_gpr 64 n s).setWidth 32).udiv ((read_gpr 64 m s).setWidth 32))) s) + 4#64)
      (write_gpr 64 d
      (BitVec.setWidth 64 (if sgn then ((read_gpr 64 n s).setWidth 32).sdiv ((read_gpr 64 m s).setWidth 32)
       else ((read_gpr 64 n s).setWidth 32).udiv ((read_gpr 64 m s).setWidth 32))) s) := by
    cases sgn <;>
    simp [divRegW, divOpcode, exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_div,
      read_gpr_zr, write_gpr_zr, hd, hn, hm, write_gpr, read_gpr32]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_msubW (s : ArmState) (d n m a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) (ha : a ≠ 31#5) :
    RegWrite s (exec_inst (msubW d n m a) s) d
      (BitVec.setWidth 64 ((read_gpr 64 a s).setWidth 32 -
        (read_gpr 64 n s).setWidth 32 * (read_gpr 64 m s).setWidth 32)) := by
  have : exec_inst (msubW d n m a) s = write_pc (read_pc (write_gpr 64 d
      (BitVec.setWidth 64 ((read_gpr 64 a s).setWidth 32 -
        (read_gpr 64 n s).setWidth 32 * (read_gpr 64 m s).setWidth 32)) s) + 4#64)
      (write_gpr 64 d (BitVec.setWidth 64 ((read_gpr 64 a s).setWidth 32 -
        (read_gpr 64 n s).setWidth 32 * (read_gpr 64 m s).setWidth 32)) s) := by
    simp [msubW, exec_inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_msub,
      read_gpr_zr, write_gpr_zr, hd, hn, hm, ha, write_gpr, read_gpr32]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem sub_udiv_mul32 (a b : BitVec 32) : a - a / b * b = a % b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hle : a.toNat / b.toNat * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
    Nat.mod_eq_of_lt (show a.toNat / b.toNat * b.toNat < 2 ^ 32 by omega)]
  have := Nat.div_add_mod a.toNat b.toNat
  rw [Nat.mul_comm] at this
  omega

theorem sub_sdiv_mul32 (a b : BitVec 32) : a - a.sdiv b * b = a.srem b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv, BitVec.toInt_srem]
  rw [Int.sub_bmod_bmod,
    ← Int.sub_bmod_bmod (x := a.toInt) (y := (a.toInt.tdiv b.toInt).bmod (2 ^ 32) * b.toInt),
    Int.bmod_mul_bmod, Int.sub_bmod_bmod]
  have hq := Int.tmod_add_tdiv_mul a.toInt b.toInt
  rw [show a.toInt - a.toInt.tdiv b.toInt * b.toInt = a.toInt.tmod b.toInt by omega,
    ← BitVec.toInt_srem]
  exact BitVec.toInt_bmod_cancel _


/-! ## 32-bit compare -/

/-- `CMP Wn, Wm` = `SUBS WZR, Wn, Wm` (32-bit). -/
def cmpRegW (n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 0#1, op := 1#1, S := 1#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := 31#5 })

theorem cmp_result32 (x y : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 33 x + BitVec.setWidth 33 (~~~y) + 1#33) = x - y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

theorem cmp_z32 (x y : BitVec 32) :
    (AddWithCarry x (~~~y) 1#1).2.z = if x = y then 1#1 else 0#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd]
  simp only [show BitVec.setWidth 33 1#1 = 1#33 by decide, cmp_result32]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ BitVec.zero 32 := by
      intro e; apply h
      have := congrArg (· + y) e
      simp only [BitVec.sub_add_cancel] at this
      simpa using this
    simp only [h, ite_false]
    rw [if_neg this]

theorem exec_cmpZeroW (s : ArmState) (n : BitVec 5) (hn : n ≠ 31#5) :
    FlagWrite s (exec_inst (cmpRegW n xzr) s)
      (AddWithCarry ((read_gpr 64 n s).setWidth 32) (~~~0#32) 1#1).2 := by
  have : exec_inst (cmpRegW n xzr) s = write_pstate
      (AddWithCarry ((read_gpr 64 n s).setWidth 32) (~~~0#32) 1#1).2 (write_pc (read_pc s + 4#64) s) := by
    simp only [cmpRegW, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, hn, xzr, decode_shift, shift_reg, read_gpr32]
  rw [this]; exact flagWrite_of _ _


/-! ## Byte reverse -/

theorem toNat_append_add {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem rev_elems_step (n : Nat) (x : BitVec (n + 8)) (h₀ : 8 ∣ n + 8) (h₁ : 0 < 8) (hn : 0 < n) :
    (rev_elems (n + 8) 8 x h₀ h₁).toNat =
      x.toNat % 2 ^ 8 * 2 ^ n + (rev_elems n 8 ((x >>> 8).setWidth n)
        (by have := Nat.dvd_sub h₀ (Nat.dvd_refl 8); simpa using this) h₁).toNat := by
  rw [rev_elems.eq_1, dif_neg (by omega)]
  simp only [BitVec.toNat_cast, toNat_append_add, BitVec.toNat_setWidth]
  congr 2 <;> simp

theorem rev_elems_8 (x : BitVec 8) (h₀ : 8 ∣ 8) (h₁ : 0 < 8) : rev_elems 8 8 x h₀ h₁ = x := by
  rw [rev_elems.eq_1, dif_pos (Nat.le_refl 8)]

theorem toNat_shr8 {m n : Nat} (y : BitVec m) (h : m = n + 8) :
    ((y >>> 8).setWidth n).toNat = y.toNat / 2 ^ 8 := by
  subst h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have := y.isLt
  rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]; exact this

theorem rev_elems_64 (x : BitVec 64) (h₀ : 8 ∣ 64) (h₁ : 0 < 8) :
    (rev_elems 64 8 x h₀ h₁).toNat =
      x.toNat / 2 ^ 56 % 256 + x.toNat / 2 ^ 48 % 256 * 2 ^ 8 + x.toNat / 2 ^ 40 % 256 * 2 ^ 16 +
      x.toNat / 2 ^ 32 % 256 * 2 ^ 24 + x.toNat / 2 ^ 24 % 256 * 2 ^ 32 + x.toNat / 2 ^ 16 % 256 * 2 ^ 40 +
      x.toNat / 2 ^ 8 % 256 * 2 ^ 48 + x.toNat % 256 * 2 ^ 56 := by
  rw [rev_elems_step 56 x h₀ h₁ (by decide)]
  rw [rev_elems_step 48 _ (by decide) h₁ (by decide)]
  rw [rev_elems_step 40 _ (by decide) h₁ (by decide)]
  rw [rev_elems_step 32 _ (by decide) h₁ (by decide)]
  rw [rev_elems_step 24 _ (by decide) h₁ (by decide)]
  rw [rev_elems_step 16 _ (by decide) h₁ (by decide)]
  rw [rev_elems_step 8 _ (by decide) h₁ (by decide)]
  rw [rev_elems_8]
  simp (disch := decide) only [toNat_shr8, Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- The byte reversal of a 64-bit value, as a sum of its bytes. -/
def revBytes (v : Nat) : Nat :=
  v / 2 ^ 56 % 256 + v / 2 ^ 48 % 256 * 2 ^ 8 + v / 2 ^ 40 % 256 * 2 ^ 16 +
    v / 2 ^ 32 % 256 * 2 ^ 24 + v / 2 ^ 24 % 256 * 2 ^ 32 + v / 2 ^ 16 % 256 * 2 ^ 40 +
    v / 2 ^ 8 % 256 * 2 ^ 48 + v % 256 * 2 ^ 56

theorem rev_vector_64 (v : BitVec 64) (h0 h1 h2 h3 h4) :
    rev_vector 64 64 8 v h0 h1 h2 h3 h4 = BitVec.ofNat 64 (revBytes v.toNat) := by
  rw [rev_vector.eq_1, dif_pos rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, rev_elems_64, BitVec.toNat_cast, BitVec.toNat_ofNat, revBytes]
  have := v.isLt
  omega

/-- `REV Xd, Xn` (64-bit byte reverse). -/
def revI (d n : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_one_source
    { sf := 1#1, S := 0#1, opcode2 := 0#5, opcode := 0b000011#6, Rn := n, Rd := d })

theorem exec_rev64 (s : ArmState) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    RegWrite s (exec_inst (revI d n) s) d (BitVec.ofNat 64 (revBytes (read_gpr 64 n s).toNat)) := by
  have : exec_inst (revI d n) s = write_pc (read_pc (write_gpr 64 d
      (BitVec.ofNat 64 (revBytes (read_gpr 64 n s).toNat)) s) + 4#64)
      (write_gpr 64 d (BitVec.ofNat 64 (revBytes (read_gpr 64 n s).toNat)) s) := by
    simp [revI, exec_inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rev,
      read_gpr_zr, write_gpr_zr, hd, hn, rev_vector_64]
  rw [this]; exact regWrite_gpr_pc _ _ _


end Recomp.Arm64
