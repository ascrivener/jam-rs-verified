import RecompArm64.Templates.Control

/-!
# One LNSym step of each instruction the control templates use (group 2c)

Kernel-only (`simp`, `omega`, `decide`). Some of these duplicate 2b's `MemInsts` lemmas under
the `Control` namespace until the two groups' builders are unified.
-/

namespace Recomp.Arm64.Control

open RecompilerCore

theorem exec_bCond (s : ArmState) (cond : BitVec 4) (imm19 : BitVec 19) :
    exec_inst (bCond cond imm19) s =
      write_pc (if ConditionHolds cond s then read_pc s + (imm19 ++ 0b00#2).signExtend 64
        else read_pc s + 4#64) s := by
  simp only [bCond, exec_inst, BR.exec_cond_branch_imm]
  have : BR.Cond_branch_imm_inst.condition_holds { imm19 := imm19, o0 := 0#1, cond := cond } s =
      ConditionHolds cond s := rfl
  simp only [this, BR.Cond_branch_imm_inst.branch_taken_pc]
  split <;> rfl

theorem exec_bImm (s : ArmState) (f : BitVec 26) :
    exec_inst (bImm f) s = write_pc (read_pc s + BitVec.signExtend 64 (f ++ 0b00#2)) s := by
  simp only [bImm, exec_inst, BR.exec_uncond_branch_imm, BR.Uncond_branch_imm_inst.branch_taken_pc]
  simp

theorem exec_brReg (s : ArmState) (n : BitVec 5) :
    exec_inst (brReg n) s = write_pc (read_gpr 64 n s) s := by
  simp [brReg, exec_inst, BR.exec_uncond_branch_reg]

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

theorem exec_subImm (s : ArmState) (d n : BitVec 5) (imm12 : BitVec 12) (hd : d ≠ 31#5) :
    exec_inst (subImm d n imm12) s = regStep s d (read_gpr 64 n s - imm12.setWidth 64) := by
  simp only [subImm, exec_inst, DPI.exec_add_sub_imm]
  simp [write_gpr_zr, hd, regStep]
  rw [zero_append_12]; congr 1
  simp only [AddWithCarry, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd, sw1, cmp_result]

theorem exec_orrShift (s : ArmState) (sh : BitVec 2) (d m : BitVec 5) (k : BitVec 6)
    (hd : d ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (orrShift sh d m k) s =
      regStep s d (shift_reg (read_gpr 64 m s) (decode_shift sh) k) := by
  simp only [orrShift, exec_inst, DPR.exec_logical_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hm, DPR.decode_op, DPR.exec_logical_shifted_reg_op,
    regStep]

theorem exec_ldrXReg (s : ArmState) (t n m : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (ldrXReg t n m) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 t (read_mem_bytes 8 (read_gpr 64 n s + read_gpr 64 m s) s) s) := by
  simp only [ldrXReg, exec_inst, LDST.exec_reg_reg_offset]
  have h1 : (1#2 : BitVec 2).lsb 1 = 0#1 := by decide
  simp [LDST.supported_reg_imm, LDST.reg_imm_operation, read_gpr_zr, write_gpr_zr, ht, hn, hm, h1]


/-! ## Branch offsets -/

/-- A word offset field of width `k` re-encodes a 4-aligned offset of magnitude below 2^(k+1). -/
theorem sext_field (k : Nat) (hk : k ≤ 60) (δ : BitVec 64) (h4 : δ.toNat % 4 = 0)
    (hr : δ.toNat < 2 ^ (k + 1) ∨ 2 ^ 64 - 2 ^ (k + 1) ≤ δ.toNat) :
    BitVec.signExtend 64 (δ.extractLsb' 2 k ++ 0b00#2) = δ := by
  apply BitVec.eq_of_toNat_eq
  have hF : (δ.extractLsb' 2 k ++ 0b00#2).toNat = δ.toNat / 4 % 2 ^ k * 4 := by
    rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    simp
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, hF]
  have hn := δ.isLt
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (k + 2 - 1) = 2 * 2 ^ k := by rw [show k + 2 - 1 = k + 1 by omega, hp]
  have hp64 : 2 ^ k * 4 ≤ 2 ^ 62 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    have e : (2:Nat) ^ 62 = 2 ^ 60 * 4 := by norm_num
    omega
  have h64 : (2:Nat) ^ 64 = 2 ^ 62 * 4 := by norm_num
  rw [hp2]
  rw [hp] at hr
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rcases hr with hr | hr
  · have e1 : δ.toNat / 4 % 2 ^ k = δ.toNat / 4 := Nat.mod_eq_of_lt (by omega)
    rw [e1]
    simp only [decide_eq_true_eq]
    split_ifs with hm <;> omega
  · obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ 62 = 2 ^ k * Q :=
      ⟨2 ^ (62 - k), by rw [← Nat.pow_add, show k + (62 - k) = 62 by omega]⟩
    have hQ1 : 1 ≤ Q := by
      rcases Q with _ | Q
      · simp at hQ
      · omega
    have hQ' : 2 ^ k * (Q - 1) = 2 ^ 62 - 2 ^ k := by rw [Nat.mul_sub, Nat.mul_one, ← hQ]
    have e1 : δ.toNat / 4 % 2 ^ k = δ.toNat / 4 - (2 ^ 62 - 2 ^ k) := by
      have e0 : δ.toNat / 4 = (δ.toNat / 4 - (2 ^ 62 - 2 ^ k)) + 2 ^ k * (Q - 1) := by omega
      conv_lhs => rw [e0]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    have hk2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; omega
    rw [hk2]
    simp only [show (2:Nat) ^ 62 = 4611686018427387904 by norm_num,
      show (2:Nat) ^ 64 = 18446744073709551616 by norm_num] at *
    generalize 2 ^ k = P at *
    clear hQ hQ'
    simp only [decide_eq_true_eq]
    split_ifs with hm <;> omega

/-- Two 4-aligned code addresses of a code of at most 2^20 bytes are within `B.cond` range. -/
theorem near_delta (cb x y : BitVec 64) (hx : (x - cb).toNat < 2 ^ 20) (hy : (y - cb).toNat < 2 ^ 20)
    (hx4 : (x - cb).toNat % 4 = 0) (hy4 : (y - cb).toNat % 4 = 0) :
    (y - x).toNat % 4 = 0 ∧ ((y - x).toNat < 2 ^ 20 ∨ 2 ^ 64 - 2 ^ 20 ≤ (y - x).toNat) := by
  have e : y - x = (y - cb) - (x - cb) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]
    have := y.isLt; have := x.isLt; have := cb.isLt; omega
  rw [e, BitVec.toNat_sub]
  have := (y - cb).isLt; have := (x - cb).isLt
  omega

/-- `B.cond` between two such addresses lands on the target. -/
theorem condField_ok (cb x y : BitVec 64) (hx : (x - cb).toNat < 2 ^ 20)
    (hy : (y - cb).toNat < 2 ^ 20) (hx4 : (x - cb).toNat % 4 = 0) (hy4 : (y - cb).toNat % 4 = 0) :
    x + (condField (y - x) ++ 0b00#2).signExtend 64 = y := by
  obtain ⟨h4, hr⟩ := near_delta cb x y hx hy hx4 hy4
  rw [condField, sext_field 19 (by decide) (y - x) h4 hr]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- `B` between two such addresses lands on the target. -/
theorem bField_ok (cb x y : BitVec 64) (hx : (x - cb).toNat < 2 ^ 20)
    (hy : (y - cb).toNat < 2 ^ 20) (hx4 : (x - cb).toNat % 4 = 0) (hy4 : (y - cb).toNat % 4 = 0) :
    x + (bField (y - x) ++ 0b00#2).signExtend 64 = y := by
  obtain ⟨h4, hr⟩ := near_delta cb x y hx hy hx4 hy4
  have hr' : (y - x).toNat < 2 ^ 27 ∨ 2 ^ 64 - 2 ^ 27 ≤ (y - x).toNat := by omega
  rw [bField, sext_field 26 (by decide) (y - x) h4 hr']
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-! ## Conditions after `CMP x, y` -/

theorem cond_hi (s : ArmState) : ConditionHolds 0b1000#4 s =
    decide (read_flag .C s = 1#1 ∧ read_flag .Z s = 0#1) := by
  have : (8#4 : BitVec 4).lsb 0 = 0#1 := by decide
  simp [ConditionHolds, this]

theorem cond_ls (s : ArmState) : ConditionHolds 0b1001#4 s =
    !decide (read_flag .C s = 1#1 ∧ read_flag .Z s = 0#1) := by
  have : (9#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]

theorem cond_gt (s : ArmState) : ConditionHolds 0b1100#4 s =
    decide (read_flag .N s = read_flag .V s ∧ read_flag .Z s = 0#1) := by
  have : (12#4 : BitVec 4).lsb 0 = 0#1 := by decide
  simp [ConditionHolds, this]

theorem cond_le (s : ArmState) : ConditionHolds 0b1101#4 s =
    !decide (read_flag .N s = read_flag .V s ∧ read_flag .Z s = 0#1) := by
  have : (13#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]

theorem cmpFlags_eq {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    decide (read_flag .Z s = 1#1) = (x == y) := by
  rw [h.2.1, cmp_z]; by_cases e : x = y <;> simp [e]

theorem cmpFlags_z0 {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    (read_flag .Z s = 0#1) ↔ x ≠ y := by
  rw [h.2.1, cmp_z]; by_cases e : x = y <;> simp [e]

/-- Every condition the control templates use, after `CMP x, y`, as a comparison of x and y. -/
theorem cond_of_cmp {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    ConditionHolds 0b0000#4 s = (x == y) ∧ ConditionHolds 0b0001#4 s = !(x == y) ∧
    ConditionHolds 0b0011#4 s = x.ult y ∧ ConditionHolds 0b0010#4 s = !x.ult y ∧
    ConditionHolds 0b1000#4 s = y.ult x ∧ ConditionHolds 0b1001#4 s = !y.ult x ∧
    ConditionHolds 0b1011#4 s = x.slt y ∧ ConditionHolds 0b1010#4 s = !x.slt y ∧
    ConditionHolds 0b1100#4 s = y.slt x ∧ ConditionHolds 0b1101#4 s = !y.slt x := by
  have hc := cmpFlags_ult h
  have hs := cmpFlags_slt h
  have hz := cmpFlags_z0 h
  have he := cmpFlags_eq h
  have hult : y.ult x = (!x.ult y && !(x == y)) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.ult]
    rw [BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj]; omega
  have hslt : y.slt x = (!x.slt y && !(x == y)) := by
    rw [Bool.eq_iff_iff]; simp [BitVec.slt]
    rw [← BitVec.toInt_inj]; omega
  have hcP : read_flag .C s = 1#1 ↔ (!x.ult y) = true := by rw [← hc]; simp
  have hsP : read_flag .N s = read_flag .V s ↔ (!x.slt y) = true := by rw [← hs]; simp
  have hzP : read_flag .Z s = 0#1 ↔ (!(x == y)) = true := by rw [hz]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cond_eq, he]
  · rw [cond_ne, he]
  · rw [cond_cc, hc, Bool.not_not]
  · rw [cond_cs, hc]
  · rw [cond_hi, hult, Bool.eq_iff_iff, decide_eq_true_iff, hcP, hzP, Bool.and_eq_true]
  · rw [cond_ls, hult, Bool.not_inj_iff, Bool.eq_iff_iff, decide_eq_true_iff, hcP, hzP,
      Bool.and_eq_true]
  · rw [cond_lt, hs, Bool.not_not]
  · rw [cond_ge, hs]
  · rw [cond_gt, hslt, Bool.eq_iff_iff, decide_eq_true_iff, hsP, hzP, Bool.and_eq_true]
  · rw [cond_le, hslt, Bool.not_inj_iff, Bool.eq_iff_iff, decide_eq_true_iff, hsP, hzP,
      Bool.and_eq_true]

end Recomp.Arm64.Control
