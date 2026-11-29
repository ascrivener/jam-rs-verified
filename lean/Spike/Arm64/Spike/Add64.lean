import Arm.Exec
import PVM.Exec

/-!
# M0 spike: the PVM `add_64` template on ARM64 (LNSym model), kernel-checked tactics only

PVM `add_64 a b d` (GP §A.5.13, jam-lean `PVM.Program.exec` on `.threeReg .add64 a b d`)
compiles to the single ARM64 instruction `ADD X(d), X(a), X(b)` (shifted register, LSL #0).
`add64_step` proves that one LNSym step of that instruction, from a native state holding the PVM
registers in X0–X12, reaches a state holding jam-lean's result registers, with the PC advanced
by 4 and no error.
-/

open BitVec

namespace Spike.Arm64

/-- `ADD Xd, Xn, Xm` (shifted register, LSL #0, 64-bit): sf=1 op=0 S=0 01011 shift=00 0 Rm
    imm6=000000 Rn Rd. -/
def encAdd (d n m : BitVec 5) : BitVec 32 :=
  0b10001011000#11 ++ m ++ 0b000000#6 ++ n ++ d

/-- Prove `extractLsb' p w (encAdd d n m) = v` bit by bit (widths up to 8). -/
macro "bvfield" : tactic => `(tactic| (
  apply BitVec.eq_of_getElem_eq; intro j hj
  simp only [encAdd, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  obtain _|_|_|_|_|_|_|_|j := j <;> simp [BitVec.getLsbD_eq_getElem] at * <;> omega))

section fields
variable (d n m : BitVec 5)
theorem f31_1 : extractLsb' 31 1 (encAdd d n m) = 1#1 := by bvfield
theorem f30_1 : extractLsb' 30 1 (encAdd d n m) = 0#1 := by bvfield
theorem f29_1 : extractLsb' 29 1 (encAdd d n m) = 0#1 := by bvfield
theorem f25_4 : extractLsb' 25 4 (encAdd d n m) = 5#4 := by bvfield
theorem f24_5 : extractLsb' 24 5 (encAdd d n m) = 11#5 := by bvfield
theorem f22_2 : extractLsb' 22 2 (encAdd d n m) = 0#2 := by bvfield
theorem f21_1 : extractLsb' 21 1 (encAdd d n m) = 0#1 := by bvfield
theorem f21_8 : extractLsb' 21 8 (encAdd d n m) = 88#8 := by bvfield
theorem f16_5 : extractLsb' 16 5 (encAdd d n m) = m := by bvfield
theorem f10_6 : extractLsb' 10 6 (encAdd d n m) = 0#6 := by bvfield
theorem f5_5 : extractLsb' 5 5 (encAdd d n m) = n := by bvfield
theorem f0_5 : extractLsb' 0 5 (encAdd d n m) = d := by bvfield
end fields

/-- LNSym's decoder maps the encoding back to `ADD (shifted register)` with these fields. -/
theorem decode_encAdd (d n m : BitVec 5) : decode_raw_inst (encAdd d n m) =
    some (ArmInst.DPR (DataProcRegInst.Add_sub_shifted_reg
      { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })) := by
  unfold decode_raw_inst decode_data_proc_reg
  simp only [f31_1, f30_1, f29_1, f25_4, f24_5, f22_2, f21_1, f21_8, f16_5, f10_6, f5_5, f0_5]
  simp +decide

/-- The register map: PVM register `k` lives in `X k` (X0–X12). A fixed projection, nothing
    computed. -/
def regMap (k : PVM.RegIdx) : BitVec 5 := BitVec.ofNat 5 k.val

theorem regMap_ne_31 (k : PVM.RegIdx) : regMap k ≠ 31#5 := by
  have := k.isLt
  intro h
  have h' := congrArg BitVec.toNat h
  simp [regMap] at h'
  omega

theorem regMap_injective {k l : PVM.RegIdx} (h : regMap k = regMap l) : k = l := by
  have hk := k.isLt; have hl := l.isLt
  have h' := congrArg BitVec.toNat h
  simp [regMap] at h'
  apply Fin.ext
  omega

/-- The native state holds the PVM registers `ω`. -/
def RegsRel (s : ArmState) (ω : PVM.Regs) : Prop :=
  ∀ k : PVM.RegIdx, read_gpr 64 (regMap k) s = (ω.get k).toBitVec

theorem toBitVec_add64 (x y : UInt64) :
    (UInt64.ofNat ((x.toNat + y.toNat) % 2 ^ 64)).toBitVec = x.toBitVec + y.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- **The `add_64` template.** One LNSym step of `ADD X(d), X(a), X(b)`, from an error-free state
    holding PVM registers `ω`, holds jam-lean's result registers for `add_64 a b d`, advances the
    PC by 4 and raises no error. jam-lean's step continues to `ı + 1 + skip(ı)` with memory
    unchanged and no memory access. -/
theorem add64_step (P : PVM.Program) (i : Nat) (μ : PVM.Memory) (ω : PVM.Regs)
    (a b d : PVM.RegIdx) (s : ArmState)
    (herr : read_err s = StateError.None)
    (hfetch : fetch_inst (read_pc s) s = some (encAdd (regMap d) (regMap a) (regMap b)))
    (hrel : RegsRel s ω) :
    let m := P.exec i (.threeReg .add64 a b d) ω μ
    RegsRel (stepi s) m.regs ∧ read_pc (stepi s) = read_pc s + 4#64 ∧
      read_err (stepi s) = StateError.None ∧
      m.status = .cont ∧ m.pc = P.next i ∧ m.mem = μ ∧ m.reads = [] ∧ m.writes = [] := by
  intro m
  have hstep : stepi s = write_gpr 64 (regMap d)
      (read_gpr 64 (regMap a) s + read_gpr 64 (regMap b) s) (write_pc (read_pc s + 4#64) s) := by
    unfold stepi
    rw [herr]
    simp only [hfetch, decode_encAdd, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, regMap_ne_31, decode_shift, shift_reg,
      fst_AddWithCarry_eq_add]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro k
    rw [hstep]
    by_cases hk : k = d
    · subst hk
      simp only [read_gpr, write_gpr, write_pc, r_of_w_same, BitVec.setWidth_eq]
      have ha := hrel a; have hb := hrel b
      simp only [read_gpr, BitVec.setWidth_eq] at ha hb
      rw [ha, hb]
      simp [m, PVM.Program.exec, PVM.Exec.threeRegAlu, PVM.Regs.get, toBitVec_add64]
    · have hne : regMap k ≠ regMap d := fun h => hk (regMap_injective h)
      simp only [read_gpr, write_gpr, write_pc, BitVec.setWidth_eq]
      rw [r_of_w_different (by simp [hne]), r_of_w_different (by simp)]
      have hk' := hrel k
      simp only [read_gpr, BitVec.setWidth_eq] at hk'
      rw [hk']
      simp [m, PVM.Program.exec, PVM.Regs.get,
        show (d : Nat) ≠ k from fun h => hk (Fin.ext h.symm)]
  · rw [hstep]; simp only [read_pc, write_gpr, write_pc]
    rw [r_of_w_different (by simp), r_of_w_same]
  · rw [hstep]; simp only [read_err, write_gpr, write_pc]
    rw [r_of_w_different (by simp), r_of_w_different (by simp)]
    exact herr

end Spike.Arm64

#print axioms Spike.Arm64.add64_step
#print axioms Spike.Arm64.decode_encAdd
