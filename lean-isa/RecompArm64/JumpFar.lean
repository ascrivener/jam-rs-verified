import RecompArm64.Encode

/-! # The far jump, executed in LNSym

`jump_far(from, to)` emits `ADR X16, #0 ; MOVZ X17, #d0 ; MOVK X17, #d1, LSL #16 ;
MOVK X17, #d2, LSL #32 ; MOVK X17, #d3, LSL #48 ; ADD X16, X16, X17 ; BR X16` with
`d = to − from`. Placed at `from`, seven LNSym steps reach `to`. The only state changes are
X16 := `to`, X17 := `d` and the PC. -/

open BitVec Aeneas.Std jam_recomp_arm64 Refines.JamRecompArm64.Encode

namespace RecompArm64.JumpFar

open RecompArm64.Encode

/-- One step of a well-formed instruction from an error-free state: LNSym executes the bridge
    image of the instruction the program holds at the PC. -/
theorem stepi_of_fetch (x : WfInst) (s : ArmState) (herr : read_err s = StateError.None)
    (hf : fetch_inst (read_pc s) s = some (encWord x.1)) :
    stepi s = exec_inst (lnsymOf x) s := by
  unfold stepi
  simp only [herr, hf, decode_encWord]

section steps
variable (s : ArmState)

theorem step_adr0 (herr : read_err s = StateError.None) (hf : fetch_inst (read_pc s) s =
      some (encWord (.Adr false 0#u8 0#u32 .X16))) :
    stepi s = w StateField.PC (read_pc s + 4#64) (w (StateField.GPR 16#5) (read_pc s) s) := by
  rw [stepi_of_fetch ⟨.Adr false 0#u8 0#u32 .X16, by decide⟩ s herr hf]
  simp [lnsymOf, exec_inst, DPI.exec_pc_rel_addressing, write_gpr_zr, write_gpr, write_pc, read_pc,
    bitBv, regBv]

theorem step_movz (c : Aeneas.Std.U16) (herr : read_err s = StateError.None)
    (hf : fetch_inst (read_pc s) s = some (encWord (.MovWide .X .Movz .H0 c .X17))) :
    stepi s = w StateField.PC (read_pc s + 4#64)
      (w (StateField.GPR 17#5) (partInstall 0 16 c.bv (BitVec.zero 64)) s) := by
  rw [stepi_of_fetch ⟨.MovWide .X .Movz .H0 c .X17, trivial⟩ s herr hf]
  simp [lnsymOf, exec_inst, DPI.exec_move_wide_imm, write_gpr_zr, write_gpr, write_pc, read_pc,
    sfBv, movBv, hwBv, regBv]
  rw [r_of_w_different (by simp)]

theorem step_movk (c : Aeneas.Std.U16) (hw : encode.Hw) (herr : read_err s = StateError.None)
    (hf : fetch_inst (read_pc s) s = some (encWord (.MovWide .X .Movk hw c .X17))) :
    stepi s = w StateField.PC (read_pc s + 4#64)
      (w (StateField.GPR 17#5)
        (partInstall (hwBv hw ++ 0b0000#4).toNat 16 c.bv (r (StateField.GPR 17#5) s)) s) := by
  rw [stepi_of_fetch ⟨.MovWide .X .Movk hw c .X17, trivial⟩ s herr hf]
  simp [lnsymOf, exec_inst, DPI.exec_move_wide_imm, write_gpr_zr, write_gpr, write_pc, read_pc,
    read_gpr_zr, read_gpr, sfBv, movBv, regBv]
  rw [r_of_w_different (by simp)]

theorem step_add1617 (herr : read_err s = StateError.None)
    (hf : fetch_inst (read_pc s) s =
      some (encWord (.AddSubReg .X false false .Lsl .X17 0#u8 .X16 .X16))) :
    stepi s = w (StateField.GPR 16#5)
      (r (StateField.GPR 16#5) s + r (StateField.GPR 17#5) s)
      (w StateField.PC (read_pc s + 4#64) s) := by
  rw [stepi_of_fetch ⟨.AddSubReg .X false false .Lsl .X17 0#u8 .X16 .X16, by decide⟩ s herr hf]
  simp [lnsymOf, exec_inst, DPR.exec_add_sub_shifted_reg, write_gpr_zr, write_gpr, write_pc,
    read_pc, read_gpr_zr, read_gpr, sfBv, bitBv, addShiftBv, regBv, decode_shift,
    shift_reg, fst_AddWithCarry_eq_add]

theorem step_br16 (herr : read_err s = StateError.None)
    (hf : fetch_inst (read_pc s) s = some (encWord (.BrReg .Br .X16))) :
    stepi s = w StateField.PC (r (StateField.GPR 16#5) s) s := by
  rw [stepi_of_fetch ⟨.BrReg .Br .X16, trivial⟩ s herr hf]
  simp [lnsymOf, exec_inst, BR.exec_uncond_branch_reg, write_pc, read_gpr, brBv, regBv]

end steps

/-- MOVZ then three MOVKs assemble `d` from its four 16-bit pieces. -/
theorem movzk_value (d : BitVec 64) :
    partInstall 48 16 (d.extractLsb' 48 16) (partInstall 32 16 (d.extractLsb' 32 16)
      (partInstall 16 16 (d.extractLsb' 16 16) (partInstall 0 16 (d.extractLsb' 0 16)
        (BitVec.zero 64)))) = d := by
  apply BitVec.eq_of_getElem_eq; intro j hj
  simp only [partInstall, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_extractLsb', BitVec.zero_eq, BitVec.getElem_zero]
  rw [← BitVec.getLsbD_eq_getElem hj]
  by_cases h1 : j < 16
  · simp [h1, show j < 32 from by omega, show j < 48 from by omega]
  by_cases h2 : j < 32
  · simp [h1, h2, show j < 48 from by omega, show j - 16 < 16 from by omega,
      show 16 + (j - 16) = j from by omega]
  by_cases h3 : j < 48
  · simp [h1, h2, h3, show j - 32 < 16 from by omega, show 32 + (j - 32) = j from by omega]
  · simp [h1, h2, h3, show j - 48 < 16 from by omega, show 48 + (j - 48) = j from by omega]

/-- Writes to the PC commute inward past register writes; X17 writes inward past X16 writes. A
    normal form for the final state. -/
theorem w_pc_gpr (a v : BitVec 64) (i : BitVec 5) (s : ArmState) :
    w StateField.PC a (w (StateField.GPR i) v s) = w (StateField.GPR i) v (w StateField.PC a s) :=
  w_of_w_commute (by simp)
theorem w_17_16 (a v : BitVec 64) (s : ArmState) :
    w (StateField.GPR 17#5) a (w (StateField.GPR 16#5) v s) =
      w (StateField.GPR 16#5) v (w (StateField.GPR 17#5) a s) :=
  w_of_w_commute (by decide)

/-- Facts about a state written by `w`: error, PC and program reads go through. -/
macro "state_facts" : tactic => `(tactic| (
  simp (disch := simp) only [read_err, read_pc, r_of_w_different, r_of_w_same, fetch_inst_of_w]))

/-- **The far jump.** From an error-free state at `pc = from` whose program holds `jump_far from to`
    at `from, from+4, …, from+24`, the next seven steps run error-free at `from + 4k`, and the state
    after them is the start state with X16 := `to`, X17 := `to − from` and PC := `to`. -/
theorem jump_far_steps (f t : Aeneas.Std.U64) (a : Aeneas.Std.Array encode.Inst 7#usize)
    (hj : encode.jump_far f t = .ok a) (i0 i1 i2 i3 i4 i5 i6 : encode.Inst)
    (ha : a.val = [i0, i1, i2, i3, i4, i5, i6]) (s : ArmState)
    (herr : read_err s = StateError.None) (hpc : read_pc s = f.bv)
    (h0 : fetch_inst f.bv s = some (encWord i0))
    (h1 : fetch_inst (f.bv + 4#64) s = some (encWord i1))
    (h2 : fetch_inst (f.bv + 8#64) s = some (encWord i2))
    (h3 : fetch_inst (f.bv + 12#64) s = some (encWord i3))
    (h4 : fetch_inst (f.bv + 16#64) s = some (encWord i4))
    (h5 : fetch_inst (f.bv + 20#64) s = some (encWord i5))
    (h6 : fetch_inst (f.bv + 24#64) s = some (encWord i6)) :
    (∀ k, k < 7 → read_err (stepi^[k] s) = StateError.None ∧
      read_pc (stepi^[k] s) = f.bv + BitVec.ofNat 64 (4 * k)) ∧
    stepi^[7] s = write_pc t.bv (write_gpr 64 16#5 t.bv (write_gpr 64 17#5 (t.bv - f.bv) s)) := by
  obtain ⟨a', c0, c1, c2, c3, hj', hval, hc0, hc1, hc2, hc3⟩ := jump_far_spec f t
  rw [hj] at hj'
  have e := Result.ok_injective hj'
  subst e
  rw [ha] at hval
  simp only [List.cons.injEq, and_true] at hval
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hval
  have herr' : r StateField.ERR s = StateError.None := herr
  have hpc' : r StateField.PC s = f.bv := hpc
  -- step 1: ADR X16, #0
  have e1 := step_adr0 s herr (by rw [hpc]; exact h0)
  rw [hpc] at e1
  -- step 2: MOVZ
  have e2 := step_movz (stepi s) c0 (by rw [e1]; state_facts; exact herr')
    (by rw [e1]; state_facts; exact h1)
  have p8 : f.bv + 4#64 + 4#64 = f.bv + 8#64 := by bv_omega
  have p12 : f.bv + 8#64 + 4#64 = f.bv + 12#64 := by bv_omega
  have p16 : f.bv + 12#64 + 4#64 = f.bv + 16#64 := by bv_omega
  have p20 : f.bv + 16#64 + 4#64 = f.bv + 20#64 := by bv_omega
  have p24 : f.bv + 20#64 + 4#64 = f.bv + 24#64 := by bv_omega
  have r1 : read_pc (stepi s) = f.bv + 4#64 := by rw [e1]; state_facts
  have q1 : read_err (stepi s) = StateError.None := by rw [e1]; state_facts; exact herr'
  have f1 : ∀ x, fetch_inst x (stepi s) = fetch_inst x s := by intro x; rw [e1]; state_facts
  -- step 3: MOVK H1
  set s1 := stepi s with hs1
  rw [r1] at e2
  have r2 : read_pc (stepi s1) = f.bv + 8#64 := by rw [e2]; state_facts; exact p8
  have q2 : read_err (stepi s1) = StateError.None := by rw [e2]; state_facts; exact q1
  have f2 : ∀ x, fetch_inst x (stepi s1) = fetch_inst x s := by intro x; rw [e2]; state_facts; exact f1 x
  set s2 := stepi s1 with hs2
  have e3 := step_movk s2 c1 .H1 q2 (by rw [r2, f2]; exact h2)
  rw [r2] at e3
  have r3 : read_pc (stepi s2) = f.bv + 12#64 := by rw [e3]; state_facts; exact p12
  have q3 : read_err (stepi s2) = StateError.None := by rw [e3]; state_facts; exact q2
  have f3 : ∀ x, fetch_inst x (stepi s2) = fetch_inst x s := by intro x; rw [e3]; state_facts; exact f2 x
  set s3 := stepi s2 with hs3
  have e4 := step_movk s3 c2 .H2 q3 (by rw [r3, f3]; exact h3)
  rw [r3] at e4
  have r4 : read_pc (stepi s3) = f.bv + 16#64 := by rw [e4]; state_facts; exact p16
  have q4 : read_err (stepi s3) = StateError.None := by rw [e4]; state_facts; exact q3
  have f4 : ∀ x, fetch_inst x (stepi s3) = fetch_inst x s := by intro x; rw [e4]; state_facts; exact f3 x
  set s4 := stepi s3 with hs4
  have e5 := step_movk s4 c3 .H3 q4 (by rw [r4, f4]; exact h4)
  rw [r4] at e5
  have r5 : read_pc (stepi s4) = f.bv + 20#64 := by rw [e5]; state_facts; exact p20
  have q5 : read_err (stepi s4) = StateError.None := by rw [e5]; state_facts; exact q4
  have f5 : ∀ x, fetch_inst x (stepi s4) = fetch_inst x s := by intro x; rw [e5]; state_facts; exact f4 x
  set s5 := stepi s4 with hs5
  have e6 := step_add1617 s5 q5 (by rw [r5, f5]; exact h5)
  rw [r5] at e6
  have r6 : read_pc (stepi s5) = f.bv + 24#64 := by rw [e6]; state_facts; exact p24
  have q6 : read_err (stepi s5) = StateError.None := by rw [e6]; state_facts; exact q5
  have f6 : ∀ x, fetch_inst x (stepi s5) = fetch_inst x s := by intro x; rw [e6]; state_facts; exact f5 x
  set s6 := stepi s5 with hs6
  have e7 := step_br16 s6 q6 (by rw [r6, f6]; exact h6)
  refine ⟨?_, ?_⟩
  · intro k hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · exact ⟨herr, by simpa using hpc⟩
    · exact ⟨q1, by simpa using r1⟩
    · exact ⟨q2, by simpa using r2⟩
    · exact ⟨q3, by simpa using r3⟩
    · exact ⟨q4, by simpa using r4⟩
    · exact ⟨q5, by simpa using r5⟩
    · exact ⟨q6, by simpa using r6⟩
    · omega
  show stepi s6 = _
  rw [e7, e6, e5, e4, e3, e2, e1]
  have hd : partInstall ((hwBv .H3 ++ 0b0000#4).toNat) 16 c3.bv
      (partInstall ((hwBv .H2 ++ 0b0000#4).toNat) 16 c2.bv
        (partInstall ((hwBv .H1 ++ 0b0000#4).toNat) 16 c1.bv
          (partInstall 0 16 c0.bv (BitVec.zero 64)))) = t.bv - f.bv := by
    rw [hc0, hc1, hc2, hc3]
    exact movzk_value _
  simp (disch := simp) only [r_of_w_different, r_of_w_same]
  have ht : f.bv + (t.bv - f.bv) = t.bv := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hd, ht]
  simp only [write_pc, write_gpr, BitVec.setWidth_eq]
  simp only [w_pc_gpr, w_17_16, w_of_w_shadow]

end RecompArm64.JumpFar
