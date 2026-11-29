import RecompArm64.Insts

/-!
# The instructions of the memory templates (group 2b), and one LNSym step of each

Kernel-only. Builders give LNSym's decoded form; the encoder child's theorem connects them to
bytes. Needs LNSym ≥ ff95be4 (register-offset loads and stores, LDRH/STRH, LDRS*).
-/

namespace Recomp.Arm64

/-! ## Builders -/

/-- `ADD Wd, Wn, Wm` (32-bit, shifted register, LSL #0): `Xd := zeroExtend (Wn + Wm)`. -/
def addRegW (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 0#1, op := 0#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- `ADD Xd, Xn, #imm12` (64-bit, no flags). -/
def addImm (d n : BitVec 5) (imm12 : BitVec 12) : ArmInst :=
  .DPI (.Add_sub_imm { sf := 1#1, op := 0#1, S := 0#1, sh := 0#1, imm12 := imm12, Rn := n, Rd := d })

/-- `CMP Xn, #imm12, LSL #(12·sh)` = `SUBS XZR, Xn, #…` (64-bit). -/
def cmpImm (n : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) : ArmInst :=
  .DPI (.Add_sub_imm { sf := 1#1, op := 1#1, S := 1#1, sh := sh, imm12 := imm12, Rn := n, Rd := 31#5 })

/-- `ORR Xd, XZR, Xm, <shift> #k` (64-bit): `Xd := shift(Xm, k)`; `shift` 0 LSL, 1 LSR, 2 ASR. -/
def orrShift (shift : BitVec 2) (d m : BitVec 5) (k : BitVec 6) : ArmInst :=
  .DPR (.Logical_shifted_reg
    { sf := 1#1, opc := 1#2, shift := shift, N := 0#1, Rm := m, imm6 := k, Rn := 31#5, Rd := d })

/-- `ORR Xd, XZR, Xm, LSR #sh` (64-bit): `Xd := Xm >>> sh`; `MOV Xd, Xm` for `sh = 0`. -/
abbrev lsrImm (d m : BitVec 5) (sh : BitVec 6) : ArmInst := orrShift 1#2 d m sh

/-- `ORR Xd, XZR, Xm, LSL #sh`. -/
abbrev lslImm (d m : BitVec 5) (sh : BitVec 6) : ArmInst := orrShift 0#2 d m sh

/-- `ORR Xd, XZR, Xm, ASR #sh`. -/
abbrev asrImm (d m : BitVec 5) (sh : BitVec 6) : ArmInst := orrShift 2#2 d m sh

/-- `ADR Xd, #(imm21)` : `Xd := pc + signExtend imm21`. -/
def adr (d : BitVec 5) (imm21 : BitVec 21) : ArmInst :=
  .DPI (.PC_rel_addressing
    { op := 0#1, immlo := imm21.extractLsb' 0 2, immhi := imm21.extractLsb' 2 19, Rd := d })

/-- Load or store, register offset (`[Xn, Xm]`, LSL #0), GPR. `size`/`opc` as in the Arm ARM. -/
def ldstReg (size opc : BitVec 2) (t n m : BitVec 5) : ArmInst :=
  .LDST (.Reg_reg_offset (Reg_reg_offset_cls.mk size 0b111#3 0#1 0#2 opc 1#1 m 0b011#3 0#1 0b10#2 n t))

/-- `CBZ Wt, label` (32-bit compare). -/
def cbzW (t : BitVec 5) (imm19 : BitVec 19) : ArmInst :=
  .BR (.Compare_branch { sf := 0#1, op := 0#1, imm19 := imm19, Rt := t })

/-- `B.cond label`. -/
def bCond (cond : BitVec 4) (imm19 : BitVec 19) : ArmInst :=
  .BR (.Cond_branch_imm { imm19 := imm19, o0 := 0#1, cond := cond })

/-- `BL label`. -/
def blImm (imm26 : BitVec 26) : ArmInst :=
  .BR (.Uncond_branch_imm { op := 1#1, imm26 := imm26 })

/-! ## One step of each -/

theorem exec_addRegW (s : ArmState) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (addRegW d n m) s =
      regStep s d ((read_gpr 32 n s + read_gpr 32 m s).setWidth 64) := by
  simp only [addRegW, exec_inst, DPR.exec_add_sub_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, fst_AddWithCarry_eq_add,
    regStep]
  simp [write_gpr]

theorem zero_append_12 (imm12 : BitVec 12) : (0#52 ++ imm12) = imm12.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp; have := imm12.isLt; omega

theorem exec_addImm (s : ArmState) (d n : BitVec 5) (imm12 : BitVec 12) (hd : d ≠ 31#5) :
    exec_inst (addImm d n imm12) s = regStep s d (read_gpr 64 n s + imm12.setWidth 64) := by
  simp only [addImm, exec_inst, DPI.exec_add_sub_imm]
  simp [write_gpr_zr, hd, fst_AddWithCarry_eq_add, regStep, zero_append_12]

theorem exec_cmpImm (s : ArmState) (n : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    FlagWrite s (exec_inst (cmpImm n imm12 sh) s)
      (AddWithCarry (read_gpr 64 n s)
        (~~~(if sh = 0#1 then imm12.setWidth 64 else imm12.setWidth 64 <<< 12)) 1#1).2 := by
  have : exec_inst (cmpImm n imm12 sh) s = write_pstate
      (AddWithCarry (read_gpr 64 n s)
        (~~~(if sh = 0#1 then imm12.setWidth 64 else imm12.setWidth 64 <<< 12)) 1#1).2
      (write_pc (read_pc s + 4#64) s) := by
    simp only [cmpImm, exec_inst, DPI.exec_add_sub_imm]
    simp [write_gpr_zr, zero_append_12]
  rw [this]; exact flagWrite_of _ _

theorem exec_lsrImm (s : ArmState) (d m : BitVec 5) (sh : BitVec 6) (hd : d ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (lsrImm d m sh) s = regStep s d (read_gpr 64 m s >>> sh.toNat) := by
  simp only [lsrImm, orrShift, exec_inst, DPR.exec_logical_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hm, decode_shift, shift_reg, DPR.decode_op,
    DPR.exec_logical_shifted_reg_op, regStep]

theorem exec_lslImm (s : ArmState) (d m : BitVec 5) (sh : BitVec 6) (hd : d ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (lslImm d m sh) s = regStep s d (read_gpr 64 m s <<< sh.toNat) := by
  simp only [lslImm, orrShift, exec_inst, DPR.exec_logical_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hm, decode_shift, shift_reg, DPR.decode_op,
    DPR.exec_logical_shifted_reg_op, regStep]

theorem exec_asrImm (s : ArmState) (d m : BitVec 5) (sh : BitVec 6) (hd : d ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (asrImm d m sh) s = regStep s d ((read_gpr 64 m s).sshiftRight sh.toNat) := by
  simp only [asrImm, orrShift, exec_inst, DPR.exec_logical_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hm, decode_shift, shift_reg, DPR.decode_op,
    DPR.exec_logical_shifted_reg_op, regStep]

theorem split21 (x : BitVec 21) : x.extractLsb' 2 19 ++ x.extractLsb' 0 2 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 2
  · simp [h]
  · simp [h, show i - 2 < 19 by omega, show 2 + (i - 2) = i by omega]

theorem exec_adr (s : ArmState) (d : BitVec 5) (imm21 : BitVec 21) (hd : d ≠ 31#5) :
    exec_inst (adr d imm21) s =
      write_pc (read_pc s + 4#64) (write_gpr 64 d (read_pc s + imm21.signExtend 64) s) := by
  simp only [adr, exec_inst, DPI.exec_pc_rel_addressing]
  simp [write_gpr_zr, hd, split21]

theorem exec_ldrbReg (s : ArmState) (t n m : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (ldstReg 0#2 1#2 t n m) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t ((read_mem_bytes 1 (read_gpr 64 n s + read_gpr 64 m s) s).setWidth 64) s) := by
  simp only [ldstReg, exec_inst, LDST.exec_reg_reg_offset]
  have h1 : (1#2 : BitVec 2).lsb 1 = 0#1 := by decide
  simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hn, hm, h1]
  simp [write_gpr]

theorem exec_cbzW (s : ArmState) (t : BitVec 5) (imm19 : BitVec 19) (ht : t ≠ 31#5) :
    exec_inst (cbzW t imm19) s =
      write_pc (if read_gpr 32 t s = 0#32 then read_pc s + (imm19 ++ 0b00#2).signExtend 64
        else read_pc s + 4#64) s := by
  simp only [cbzW, exec_inst, BR.exec_compare_branch]
  simp [BR.Compare_branch_inst.condition_holds, BR.Compare_branch_inst.branch_taken_pc,
    read_gpr_zr, ht]

theorem exec_bCond (s : ArmState) (cond : BitVec 4) (imm19 : BitVec 19) :
    exec_inst (bCond cond imm19) s =
      write_pc (if ConditionHolds cond s then read_pc s + (imm19 ++ 0b00#2).signExtend 64
        else read_pc s + 4#64) s := by
  simp only [bCond, exec_inst, BR.exec_cond_branch_imm]
  have : BR.Cond_branch_imm_inst.condition_holds { imm19 := imm19, o0 := 0#1, cond := cond } s =
      ConditionHolds cond s := rfl
  simp only [this, BR.Cond_branch_imm_inst.branch_taken_pc]
  split <;> rfl

theorem exec_blImm (s : ArmState) (imm26 : BitVec 26) :
    exec_inst (blImm imm26) s =
      write_pc (read_pc s + (imm26 ++ 0b00#2).signExtend 64)
        (write_gpr 64 30#5 (read_pc s + 4#64) s) := by
  simp only [blImm, exec_inst, BR.exec_uncond_branch_imm]
  simp [BR.Uncond_branch_imm_inst.branch_taken_pc]

/-! ## Loads and stores of every width (register offset) -/

/-- The `size` field of an `n`-octet access (used by the memory templates). -/
def sizeOf : Nat → BitVec 2
  | 1 => 0#2 | 2 => 1#2 | 4 => 2#2 | _ => 3#2

theorem exec_load (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (s : ArmState) (t b m : BitVec 5)
    (ht : t ≠ 31#5) (hb : b ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (ldstReg (sizeOf n) 1#2 t b m) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t ((read_mem_bytes n (read_gpr 64 b s + read_gpr 64 m s) s).setWidth 64) s) := by
  have h1 : (1#2 : BitVec 2).lsb 1 = 0#1 := by decide
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [sizeOf, ldstReg, exec_inst, LDST.exec_reg_reg_offset] <;>
    simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hb, hm, h1] <;>
    simp [write_gpr]

theorem exec_loadS (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4) (s : ArmState) (t b m : BitVec 5)
    (ht : t ≠ 31#5) (hb : b ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (ldstReg (sizeOf n) 2#2 t b m) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t ((read_mem_bytes n (read_gpr 64 b s + read_gpr 64 m s) s).signExtend 64) s) := by
  have h1 : (2#2 : BitVec 2).lsb 1 = 1#1 := by decide
  have h0 : (2#2 : BitVec 2).lsb 0 = 0#1 := by decide
  rcases hn with rfl | rfl | rfl <;>
    simp only [sizeOf, ldstReg, exec_inst, LDST.exec_reg_reg_offset] <;>
    simp [LDST.supported_reg_imm, LDST.reg_imm_signed_load, read_gpr_zr, write_gpr_zr, ht, hb, hm,
      h1, h0] <;>
    (generalize hw : (if (2#2 : BitVec 2).lsb 0 = 0#1 then 64 else 32) = w
     obtain rfl : w = 64 := by rw [← hw, if_pos h0]
     rfl)

theorem exec_store (n : Nat) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (s : ArmState) (t b m : BitVec 5)
    (ht : t ≠ 31#5) (hb : b ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (ldstReg (sizeOf n) 0#2 t b m) s =
      write_pc (read_pc s + 4#64)
        (write_mem_bytes n (read_gpr 64 b s + read_gpr 64 m s) ((read_gpr 64 t s).setWidth (n * 8)) s) := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [sizeOf, ldstReg, exec_inst, LDST.exec_reg_reg_offset] <;>
    simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hb, hm,
      ldst_read] <;>
    (try congr 2) <;> (try simp [read_gpr])

/-! ## For the slow-path stub -/

/-- `ADD Wd, Wn, #imm12` (32-bit, no flags): `Xd := zeroExtend (Wn + imm)`. -/
def addImmW (d n : BitVec 5) (imm12 : BitVec 12) : ArmInst :=
  .DPI (.Add_sub_imm { sf := 0#1, op := 0#1, S := 0#1, sh := 0#1, imm12 := imm12, Rn := n, Rd := d })

/-- `SUB Wd, Wn, #imm12` (32-bit, no flags). -/
def subImmW (d n : BitVec 5) (imm12 : BitVec 12) : ArmInst :=
  .DPI (.Add_sub_imm { sf := 0#1, op := 1#1, S := 0#1, sh := 0#1, imm12 := imm12, Rn := n, Rd := d })

/-- `CBNZ Wt, label`. -/
def cbnzW (t : BitVec 5) (imm19 : BitVec 19) : ArmInst :=
  .BR (.Compare_branch { sf := 0#1, op := 1#1, imm19 := imm19, Rt := t })

/-- `ORR Xd, Xn, Xm, LSL #k` (64-bit): `Xd := Xn ||| (Xm <<< k)`. -/
def orrLsl (d n m : BitVec 5) (k : BitVec 6) : ArmInst :=
  .DPR (.Logical_shifted_reg
    { sf := 1#1, opc := 1#2, shift := 0#2, N := 0#1, Rm := m, imm6 := k, Rn := n, Rd := d })

theorem exec_addImmW (s : ArmState) (d n : BitVec 5) (imm12 : BitVec 12) (hd : d ≠ 31#5) :
    exec_inst (addImmW d n imm12) s =
      regStep s d ((read_gpr 32 n s + imm12.setWidth 32).setWidth 64) := by
  simp only [addImmW, exec_inst, DPI.exec_add_sub_imm]
  simp [write_gpr_zr, hd, fst_AddWithCarry_eq_add, regStep, write_gpr, zero_append_12]

theorem exec_subImmW (s : ArmState) (d n : BitVec 5) (imm12 : BitVec 12) (hd : d ≠ 31#5) :
    exec_inst (subImmW d n imm12) s =
      regStep s d ((read_gpr 32 n s - imm12.setWidth 32).setWidth 64) := by
  simp only [subImmW, exec_inst, DPI.exec_add_sub_imm]
  simp [write_gpr_zr, hd, fst_AddWithCarry_eq_sub_neg, regStep, write_gpr, zero_append_12]

theorem exec_cbnzW (s : ArmState) (t : BitVec 5) (imm19 : BitVec 19) (ht : t ≠ 31#5) :
    exec_inst (cbnzW t imm19) s =
      write_pc (if read_gpr 32 t s = 0#32 then read_pc s + 4#64
        else read_pc s + (imm19 ++ 0b00#2).signExtend 64) s := by
  simp only [cbnzW, exec_inst, BR.exec_compare_branch]
  simp [BR.Compare_branch_inst.condition_holds, BR.Compare_branch_inst.branch_taken_pc,
    read_gpr_zr, ht]

theorem exec_orrLsl (s : ArmState) (d n m : BitVec 5) (k : BitVec 6) (hd : d ≠ 31#5)
    (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (orrLsl d n m k) s = regStep s d (read_gpr 64 n s ||| read_gpr 64 m s <<< k.toNat) := by
  simp only [orrLsl, exec_inst, DPR.exec_logical_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, DPR.decode_op,
    DPR.exec_logical_shifted_reg_op, regStep]

end Recomp.Arm64
