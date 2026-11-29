import RecompArm64.Encode

/-! # The long jump, executed in LNSym

`jump_long(from, to)` emits `ADRP X16 ; ADD X16, X16, #lo12 ; BR X16`. Placed at `from`, three LNSym
steps reach `to`, and the only state change is X16 := `to` (and the PC). -/

open BitVec Aeneas.Std jam_recomp_arm64 Refines.JamRecompArm64.Encode

namespace RecompArm64.JumpLong

/-- ADRP's page base: clearing the low 12 bits is shifting them out and back. -/
theorem partInstall_page (x : BitVec 64) : partInstall 0 12 0#12 x = x >>> 12 <<< 12 := by
  apply BitVec.eq_of_getElem_eq; intro j hj
  simp only [partInstall, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight, BitVec.getElem_setWidth,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, BitVec.shiftLeft_zero]
  by_cases h : j < 12 <;> simp [h, hj]
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  congr 1
  omega

open RecompArm64.Encode

theorem jump_long_steps (f t : Aeneas.Std.U64) (a : Aeneas.Std.Array encode.Inst 3#usize)
    (hj : encode.jump_long f t = .ok (some a)) (i0 i1 i2 : encode.Inst)
    (ha : a.val = [i0, i1, i2]) (s : ArmState)
    (herr : read_err s = StateError.None) (hpc : read_pc s = f.bv)
    (h0 : fetch_inst f.bv s = some (encWord i0))
    (h1 : fetch_inst (f.bv + 4#64) s = some (encWord i1))
    (h2 : fetch_inst (f.bv + 8#64) s = some (encWord i2)) :
    read_err (stepi s) = StateError.None ∧ read_pc (stepi s) = f.bv + 4#64 ∧
    read_err (stepi (stepi s)) = StateError.None ∧ read_pc (stepi (stepi s)) = f.bv + 8#64 ∧
    stepi (stepi (stepi s)) = write_pc t.bv (write_gpr 64 16#5 t.bv s) := by
  obtain ⟨r, hr, -, hsome⟩ := jump_long_spec f t
  rw [hj] at hr
  have e := Result.ok_injective hr
  subst e
  obtain ⟨immlo, immhi, lo12, hval, hl, hh, hc, harith⟩ := hsome a rfl
  rw [ha] at hval
  simp only [List.cons.injEq, and_true] at hval
  obtain ⟨rfl, rfl, rfl⟩ := hval
  have d0 := decode_encWord ⟨.Adr true immlo immhi .X16, ⟨hl, hh⟩⟩
  have d1 := decode_encWord ⟨.AddSubImm .X false false false lo12 .X16 .X16, hc⟩
  have d2 := decode_encWord ⟨.BrReg .Br .X16, trivial⟩
  simp only [lnsymOf, ofNatLT_val, sfBv, bitBv, regBv, brBv] at d0 d1 d2
  -- step 1: ADRP
  have s1 : stepi s = write_pc (f.bv + 4#64) (write_gpr 64 16#5
      (partInstall 0 12 0#12 f.bv + signExtend 64 (immhi.bv.setWidth 19 ++ immlo.bv.setWidth 2 ++
        BitVec.zero 12)) s) := by
    unfold stepi
    simp only [herr, hpc, h0, d0]
    simp [exec_inst, DPI.exec_pc_rel_addressing, write_gpr_zr, hpc]
  have herr' : r StateField.ERR s = StateError.None := herr
  -- step 2: ADD
  have s2 : stepi (stepi s) = w (StateField.GPR 16#5)
      (partInstall 0 12 0#12 f.bv +
        signExtend 64 (setWidth 19 (U32.bv immhi) ++ setWidth 2 (U8.bv immlo) ++ 0#12) +
        (0#52 ++ setWidth 12 (U16.bv lo12)))
      (w StateField.PC (f.bv + 4#64 + 4#64) (w StateField.PC (f.bv + 4#64)
        (w (StateField.GPR 16#5) (partInstall 0 12 0#12 f.bv +
          signExtend 64 (setWidth 19 (U32.bv immhi) ++ setWidth 2 (U8.bv immlo) ++ 0#12)) s))) := by
    rw [s1]
    unfold stepi
    simp (disch := simp) only [read_err, read_pc, write_pc, write_gpr, r_of_w_different,
      r_of_w_same, fetch_inst_of_w, herr', h1, d1]
    simp (disch := simp) only [exec_inst, DPI.exec_add_sub_imm, write_gpr_zr, write_gpr, read_gpr,
      write_pc, read_pc, r_of_w_different, r_of_w_same]
    simp
    rw [r_of_w_same, fst_AddWithCarry_eq_add]
  have h8 : f.bv + 4#64 + 4#64 = f.bv + 8#64 := by bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [s1]; simp (disch := simp) only [read_err, write_pc, write_gpr, r_of_w_different, herr']
  · rw [s1]; simp (disch := simp) only [read_pc, write_pc, write_gpr, r_of_w_different, r_of_w_same]
  · rw [s2]; simp (disch := simp) only [read_err, r_of_w_different, herr']
  · rw [s2, ← h8]; simp (disch := simp) only [read_pc, r_of_w_different, r_of_w_same]
  rw [s2]
  -- step 3: BR
  unfold stepi
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w,
    herr', h8, h2, d2]
  simp (disch := simp) only [exec_inst, BR.exec_uncond_branch_reg, read_gpr, write_pc,
    r_of_w_different, r_of_w_same]
  simp
  rw [r_of_w_same]
  have hv : partInstall 0 12 0#12 f.bv +
      signExtend 64 (setWidth 19 (U32.bv immhi) ++ setWidth 2 (U8.bv immlo) ++ 0#12) +
      (0#52 ++ setWidth 12 (U16.bv lo12)) = t.bv := by
    rw [partInstall_page, ← harith]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_append]
    omega
  rw [hv, w_of_w_shadow, w_of_w_commute (by simp), w_of_w_shadow, w_of_w_commute (by simp),
    w_of_w_shadow]
  simp [write_pc, write_gpr]

end RecompArm64.JumpLong
