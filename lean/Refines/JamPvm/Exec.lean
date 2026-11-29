import Refines.JamPvm.Control
import Refines.JamPvm.Alu
import Spec.JamPvm.Exec

/-! # Rust regular execution refines jam-lean's on the non-memory rows (GP v0.8.1 §A.5)

`P := Bridge.Pvm.programOf prog`. Registers are bridged by `Bridge.Pvm.regsOf`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm Refines.JamPvmAlu

theorem regsOf_get (regs : Std.Array U64 13#usize) (k : instr.Reg) :
    ((regsOf regs).get (reg k)).toNat = (regs.val[(reg k).val]'(by simp)).val := by
  simp [regsOf, PVM.Regs.get]

/-- $\varphi_k$. -/
theorem regs_get_spec (regs : Std.Array U64 13#usize) (k : instr.Reg) :
    exec.get regs k ⦃ r => r.val = ((regsOf regs).get (reg k)).toNat ⦄ := by
  unfold exec.get
  step with reg_index_spec as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [regsOf_get, hr]
  simp only [hi]

/-- $\varphi$ with $\varphi_k = v$. -/
theorem regs_set_spec (regs : Std.Array U64 13#usize) (k : instr.Reg) (v : U64) :
    exec.set regs k v ⦃ r => regsOf r = (regsOf regs).set (reg k) (UInt64.ofNat v.val) ⦄ := by
  unfold exec.set
  step with reg_index_spec as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr]
  apply Vector.ext
  intro j hj
  simp only [regsOf, Vector.getElem_set, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
    Std.Array.set_val_eq, List.getElem_set]
  simp only [hi]
  split <;> rfl

/-- $(a + b) \bmod 2^{32}$. -/
theorem jump_addr_spec (a b : U64) :
    exec.jump_addr a b ⦃ r => r.val = (a.val + b.val) % 2 ^ 32 ⦄ := by
  unfold exec.jump_addr
  step*
  rw [r_post, i_post, core.num.U64.wrapping_add_val_eq, i1_post]
  have h1 : (1 <<< 32 % U64.size : Nat) = 2 ^ 32 := by simp [U64.size, U64.numBits]
  have h2 : UScalar.size UScalarTy.U64 = 2 ^ 32 * 2 ^ 32 := by simp [U64.size, U64.numBits]
  rw [h1, h2, Nat.mod_mul_right_mod]

theorem reg_imm_branch_cond_spec (op : instr.RegImmOffsetOp) (a x : U64) :
    exec.reg_imm_branch_cond op a x ⦃ r =>
      r = PVM.Exec.regImmBranchCond (RegImmOffsetOp.toLean op) a.val x.val ⦄ := by
  rw [Spec.Pvm.regImmBranchCond_eq]
  cases op <;> simp only [exec.reg_imm_branch_cond, RegImmOffsetOp.toLean]
  all_goals first
    | (simp only [WP.spec_ok]; simp [UScalar.lt_equiv, UScalar.le_equiv, UScalar.eq_equiv]; done)
    | (simp only [WP.spec_ok]; rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]; done)
    | (step with Refines.JamPvmAlu.s64_spec as ⟨p, hp⟩
       step with Refines.JamPvmAlu.s64_spec as ⟨q, hq⟩
       rw [← hp, ← hq]; simp only [decide_eq_decide]; scalar_tac)
    | simp

theorem two_reg_branch_cond_spec (op : instr.TwoRegOffsetOp) (a b : U64) :
    exec.two_reg_branch_cond op a b ⦃ r =>
      r = PVM.Exec.twoRegBranchCond (TwoRegOffsetOp.toLean op) a.val b.val ⦄ := by
  rw [Spec.Pvm.twoRegBranchCond_eq]
  cases op <;> simp only [exec.two_reg_branch_cond, TwoRegOffsetOp.toLean]
  all_goals first
    | (simp only [WP.spec_ok]; simp [UScalar.lt_equiv, UScalar.le_equiv, UScalar.eq_equiv]; done)
    | (simp only [WP.spec_ok]; rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]; done)
    | (step with Refines.JamPvmAlu.s64_spec as ⟨p, hp⟩
       step with Refines.JamPvmAlu.s64_spec as ⟨q, hq⟩
       rw [← hp, ← hq]; simp only [decide_eq_decide]; scalar_tac)

/-- E1: the regular execution of every non-memory row, for every memory μ. -/
theorem exec_reg_spec (prog : program.Program) (i : Usize) (ins : instr.Instr)
    (regs : Std.Array U64 13#usize) (μ : PVM.Memory)
    (hc : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max)
    (hm : Spec.Pvm.isMemRowTmp (Instr.toLean ins) = false) :
    exec.exec_reg prog i ins regs ⦃ r =>
      statusOf r.1 = ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) μ).status ∧
      r.2.1.val = ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) μ).pc ∧
      regsOf r.2.2 = ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) μ).regs ⦄ := by
  unfold exec.exec_reg
  step with next_spec as ⟨n, hn⟩
  cases ins
  case NoArgs o =>
    cases o <;> dsimp only
    · simp [Instr.toLean, NoArgsOp.toLean, Spec.Pvm.exec_trap, statusOf, hn]
    · simp only [Instr.toLean, NoArgsOp.toLean, Spec.Pvm.exec_fallthrough]
      have hn' : n.val ≤ I128.max := by
        rcases Usize.bounds_eq with h | h <;> scalar_tac
      step with UScalar.hcast_inBounds_spec as ⟨b, hb⟩
      step with sjump_spec as ⟨s, pc, hs, hpc⟩
      rw [hb, hn] at hs hpc
      exact ⟨hs, hpc⟩
    · simp [Instr.toLean, NoArgsOp.toLean, Spec.Pvm.exec_unlikely, statusOf, hn]
  case OneImm o x =>
    cases o
    simp [Instr.toLean, OneImmOp.toLean, Spec.Pvm.exec_ecalli, statusOf, hn]
  case RegExtImm o a x =>
    cases o; dsimp only
    step with regs_set_spec as ⟨r, hr⟩
    simp [Instr.toLean, RegExtImmOp.toLean, Spec.Pvm.exec_loadImm64, statusOf, hn, hr]
  case TwoImm => simp [Instr.toLean, Spec.Pvm.isMemRowTmp] at hm
  case OneOffset o x =>
    cases o; dsimp only
    step with sjump_spec as ⟨s, pc, hs, hpc⟩
    simp only [Instr.toLean, OneOffsetOp.toLean, Spec.Pvm.exec_jump]
    exact ⟨hs, hpc, by simp⟩
  case RegImm o a x =>
    cases o <;> dsimp only <;>
      try (simp [Instr.toLean, RegImmOp.toLean, Spec.Pvm.isMemRowTmp] at hm; done)
    · step with regs_get_spec as ⟨v, hv⟩
      step with jump_addr_spec as ⟨t, ht⟩
      step with djump_spec as ⟨s, pc, hs, hpc⟩
      simp only [Instr.toLean, RegImmOp.toLean, Spec.Pvm.exec_jumpInd, imm_toNat]
      rw [ht, hv] at hs hpc
      exact ⟨hs, hpc, by simp⟩
    · step with regs_set_spec as ⟨r, hr⟩
      simp [Instr.toLean, RegImmOp.toLean, Spec.Pvm.exec_loadImm, statusOf, hn, hr]
  case RegTwoImm => simp [Instr.toLean, Spec.Pvm.isMemRowTmp] at hm
  case RegImmOffset o a x y =>
    cases o <;> dsimp only
    · step with sjump_spec as ⟨s, pc, hs, hpc⟩
      step with regs_set_spec as ⟨r, hr⟩
      simp only [Instr.toLean, RegImmOffsetOp.toLean, Spec.Pvm.exec_loadImmJump, imm_toNat]
      exact ⟨hs, hpc, hr⟩
    all_goals
      step with regs_get_spec as ⟨v, hv⟩
      step with reg_imm_branch_cond_spec as ⟨c, hc'⟩
      step with branch_spec as ⟨s, pc, hs, hpc⟩
      simp only [Instr.toLean]
      rw [Spec.Pvm.exec_branchImm _ _ _ _ _ (by simp [RegImmOffsetOp.toLean])]
      simp only [imm_toNat]
      rw [hc', hv] at hs hpc
      exact ⟨hs, hpc, by simp⟩
  case TwoReg o d a =>
    dsimp only
    step with regs_get_spec as ⟨v, hv⟩
    step with two_reg_alu_spec as ⟨w, hw⟩
    step with regs_set_spec as ⟨r, hr⟩
    simp only [Instr.toLean, Spec.Pvm.exec_twoReg, statusOf, hn, true_and]
    rw [hr, hw, hv]
  case TwoRegImm o a b x =>
    dsimp only
    step with regs_get_spec as ⟨v, hv⟩
    step with regs_get_spec as ⟨v', hv'⟩
    step with two_reg_imm_alu_spec as ⟨w, hw⟩
    rw [hv, hv'] at hw
    cases w with
    | none =>
      have := Spec.Pvm.twoRegImmAlu_isSome (TwoRegImmOp.toLean o) (reg a) (reg b) (UInt64.ofNat x.val)
        ((regsOf regs).get (reg a)).toNat ((regsOf regs).get (reg b)).toNat x.val hm
      rw [← hw] at this
      simp at this
    | some z =>
      dsimp only
      step with regs_set_spec as ⟨r, hr⟩
      simp only [Instr.toLean]
      rw [Spec.Pvm.exec_twoRegImm _ _ _ _ _ _ _ _ z.val (by rw [imm_toNat, ← hw]; rfl)]
      simp only [statusOf, hn, true_and]
      exact hr
  case TwoRegOffset o a b x =>
    dsimp only
    step with regs_get_spec as ⟨v, hv⟩
    step with regs_get_spec as ⟨v', hv'⟩
    step with two_reg_branch_cond_spec as ⟨c, hc'⟩
    step with branch_spec as ⟨s, pc, hs, hpc⟩
    simp only [Instr.toLean, Spec.Pvm.exec_twoRegOffset]
    rw [hc', hv, hv'] at hs hpc
    exact ⟨hs, hpc, by simp⟩
  case TwoRegTwoImm o a b x y =>
    cases o; dsimp only
    step with regs_get_spec as ⟨v, hv⟩
    step with jump_addr_spec as ⟨t, ht⟩
    step with djump_spec as ⟨s, pc, hs, hpc⟩
    step with regs_set_spec as ⟨r, hr⟩
    simp only [Instr.toLean, TwoRegTwoImmOp.toLean, Spec.Pvm.exec_loadImmJumpInd, imm_toNat]
    rw [ht, hv] at hs hpc
    exact ⟨hs, hpc, hr⟩
  case ThreeReg o a b d =>
    dsimp only
    step with regs_get_spec as ⟨v, hv⟩
    step with regs_get_spec as ⟨v', hv'⟩
    step with regs_get_spec as ⟨v'', hv''⟩
    step with three_reg_alu_spec as ⟨w, hw⟩
    step with regs_set_spec as ⟨r, hr⟩
    simp only [Instr.toLean, Spec.Pvm.exec_threeReg, statusOf, hn, true_and]
    rw [hr, hw, hv, hv', hv'']

end Refines.JamPvm
