import Refines.JamPvm.Control
import Refines.JamPvm.Alu
import Spec.JamPvm.Exec
import Refines.JamPvm.ExecMem
import Refines.JamPvm.GasCharge
import Refines.JamPvm.Blob
import Refines.JamPvm.PsiBounds

/-! # Rust regular execution refines jam-lean's on the non-memory rows (GP v0.8.1 §A.5)

`P := Bridge.Pvm.programOf prog`. Registers are bridged by `Bridge.Pvm.regsOf`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm Bridge.Pvm Refines.JamPvmAlu

theorem regsOf_get (regs : Std.Array U64 13#usize) (k : instr.Reg) :
    ((regsOf regs).get (reg k)).toNat = (regs.val[(reg k).val]'(by simp)).val := by
  rw [Spec.Pvm.regs_get_eq]
  simp [regsOf]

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
    (hm : Spec.Pvm.isMemRow (Instr.toLean ins) = false) :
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
  case TwoImm => simp [Instr.toLean, Spec.Pvm.isMemRow] at hm
  case OneOffset o x =>
    cases o; dsimp only
    step with sjump_spec as ⟨s, pc, hs, hpc⟩
    simp only [Instr.toLean, OneOffsetOp.toLean, Spec.Pvm.exec_jump]
    exact ⟨hs, hpc, by simp⟩
  case RegImm o a x =>
    cases o <;> dsimp only <;>
      try (simp [Instr.toLean, RegImmOp.toLean, Spec.Pvm.isMemRow] at hm; done)
    · step with regs_get_spec as ⟨v, hv⟩
      step with jump_addr_spec as ⟨t, ht⟩
      step with djump_spec as ⟨s, pc, hs, hpc⟩
      simp only [Instr.toLean, RegImmOp.toLean, Spec.Pvm.exec_jumpInd, imm_toNat]
      rw [ht, hv] at hs hpc
      exact ⟨hs, hpc, by simp⟩
    · step with regs_set_spec as ⟨r, hr⟩
      simp [Instr.toLean, RegImmOp.toLean, Spec.Pvm.exec_loadImm, statusOf, hn, hr]
  case RegTwoImm => simp [Instr.toLean, Spec.Pvm.isMemRow] at hm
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

/-! ## $\Psi_1$ -/

theorem continues_or_host_spec (s : exec.Status) :
    exec.continues_or_host s ⦃ r => r = PVM.Program.Status.continuesOrHost (statusOf s) ⦄ := by
  rw [Spec.Pvm.continuesOrHost_eq]
  cases s <;> simp [exec.continues_or_host, statusOf]

theorem is_mem_instr_spec (ins : instr.Instr) :
    exec_mem.is_mem_instr ins ⦃ r => r = Spec.Pvm.isMemRow (Instr.toLean ins) ⦄ := by
  cases ins with
  | RegImm op _ _ =>
    cases op <;> simp [exec_mem.is_mem_instr, Spec.Pvm.isMemRow, Instr.toLean, RegImmOp.toLean]
  | TwoRegImm op _ _ _ =>
    cases op <;> simp [exec_mem.is_mem_instr, Spec.Pvm.isMemRow, Instr.toLean, TwoRegImmOp.toLean]
  | _ => simp [exec_mem.is_mem_instr, Spec.Pvm.isMemRow, Instr.toLean]

/-- The charged flag of $\Psi_1$: $\tilde\varrho^\ast = \tilde\varrho' \wedge \neg(\mathbf{c}_\imath \in T \wedge \varepsilon^\ast \in \{\blacktriangleright\} \cup \{\hbar\})$. -/
theorem step_flag_spec (prog : program.Program) (i : Usize) (s : exec.Status) (pc : Usize)
    (g1 : U64) (ch : Bool) (regs1 : Std.Array U64 13#usize) (mem1 : memory.Memory) :
    (if ch = true then do
        let i1 ← operands.zeta prog.code i 0#usize
        let b ← terminator.is_terminator i1
        let b1 ← if b = true then exec.continues_or_host s else ok false
        ok ((s, pc, g1, decide ¬b1 = true), regs1, mem1)
      else ok ((s, pc, g1, false), regs1, mem1) : Result _) ⦃ r =>
      r = ((s, pc, g1, ch && !(PVM.isTerminator ((programOf prog).zeta i.val) &&
        PVM.Program.Status.continuesOrHost (statusOf s))), regs1, mem1) ⦄ := by
  split
  · rename_i hch
    step with zeta_spec (programOf prog) prog.code rfl i 0#usize as ⟨z, hz⟩
    step with is_terminator_spec as ⟨t, ht⟩
    have hz' : (programOf prog).zeta i.val = z.val := by rw [hz]; simp
    rw [hz', ← ht, hch]
    split
    · rename_i ht1
      step with continues_or_host_spec as ⟨b1, hb1⟩
      rw [← hb1, ht1]; simp
    · rename_i ht1
      simp [ht1]
  · rename_i hch
    simp [hch]

/-- $\Psi_1$ after gas charging continues, for the decoded instruction `ins`. -/
theorem step_cont_spec (prog : program.Program) (i : Usize) (ins : instr.Instr)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (g1 : U64) (ch : Bool)
    (hc : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max)
    (hinv : MemInv mem) :
    (do
      let x_1 ← exec_mem.is_mem_instr ins
      let (regs1, mem1, (s, pc)) ←
        if x_1 = true then do
            let (p, regs2, mem2) ← exec_mem.exec_mem prog i ins regs mem
            ok (regs2, mem2, p)
          else do
            let (s1, pc1, r) ← exec.exec_reg prog i ins regs
            ok (r, mem, s1, pc1)
      if ch = true then do
          let i1 ← operands.zeta prog.code i 0#usize
          let b ← terminator.is_terminator i1
          let b1 ← if b = true then exec.continues_or_host s else ok false
          ok ((s, pc, g1, decide ¬b1 = true), regs1, mem1)
        else ok ((s, pc, g1, false), regs1, mem1) : Result _) ⦃ r =>
      MemInv r.2.2 ∧
      (statusOf r.1.1, r.1.2.1.val, regsOf r.2.1, memoryOf r.2.2) =
        PVM.Program.finalState .cont i.val (regsOf regs) (memoryOf mem)
          ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) (memoryOf mem))
          (PVM.memoryException (memoryOf mem)
            ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) (memoryOf mem)).reads
            ((programOf prog).exec i.val (Instr.toLean ins) (regsOf regs) (memoryOf mem)).writes) ∧
      r.1.2.2.1 = g1 ∧
      r.1.2.2.2 = (ch && !(PVM.isTerminator ((programOf prog).zeta i.val) &&
        PVM.Program.Status.continuesOrHost (statusOf r.1.1))) ⦄ := by
  step with is_mem_instr_spec as ⟨b, hb⟩
  split
  · rename_i hb1
    have hm : exec_mem.is_mem_instr ins = ok true := by
      rw [(Refines.JamPvmExecMem.exec_mem_rows ins)]; rw [← hb, hb1]
    step with Refines.JamPvmExecMem.exec_mem_spec prog i ins regs mem hm hinv hi as
      ⟨p, hinv2, heq⟩
    obtain ⟨⟨s2, pc2⟩, regs2, mem2⟩ := p
    try simp only [bind_tc_ok]
    step with step_flag_spec as ⟨r, hr⟩
    rw [hr]
    exact ⟨hinv2, heq, rfl, rfl⟩
  · rename_i hb1
    have hm : Spec.Pvm.isMemRow (Instr.toLean ins) = false := by rw [← hb]; simpa using hb1
    step with exec_reg_spec prog i ins regs (memoryOf mem) hc hi hm as ⟨t, hs, hpc, hr⟩
    obtain ⟨s1, pc1, r⟩ := t
    try simp only [bind_tc_ok]
    obtain ⟨hμ, hrd, hwr⟩ := Spec.Pvm.exec_nonmem_frame (programOf prog) i.val (regsOf regs)
      (memoryOf mem) _ hm
    step with step_flag_spec as ⟨r', hr'⟩
    rw [hr', hrd, hwr, Spec.Pvm.memoryException_nil, Spec.Pvm.finalState_none, hμ, hs, hpc, hr]
    exact ⟨hinv, rfl, rfl, rfl⟩

/-- P1: $\Psi_1$. -/
theorem step_spec (prog : program.Program) (i : Usize) (gas : U64) (charged : Bool)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory)
    (hc : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max)
    (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) (h64 : 2 ^ 32 < Usize.max)
    (hinv : MemInv mem) :
    exec.step prog i gas charged regs mem ⦃ r =>
      MemInv r.2.2 ∧
      statusOf r.1.1 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).status ∧
      r.1.2.1.val = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).pc ∧
      r.1.2.2.1.val = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).gas.toNat ∧
      r.1.2.2.2 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).charged ∧
      regsOf r.2.1 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).regs ∧
      memoryOf r.2.2 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).mem ⦄ := by
  unfold exec.step exec.step_charged
  rw [Spec.Pvm.step_eq]
  step with charge_gas_spec as ⟨g, g1, ch, hg, hg1, hch⟩
  generalize hG : (programOf prog).chargeGas i.val (UInt64.ofNat gas.val) charged = G at hg hg1 hch ⊢
  cases g
  case Cont =>
    have hG1 : G.1 = .cont := by rw [← hg]; rfl
    rw [hG1]
    step with decode_spec (programOf prog) prog.code prog.mask rfl rfl i as ⟨o, ho⟩
    cases o with
    | none =>
      have hd : ((programOf prog).decode i.val).getD (.noArgs .trap) =
          Instr.toLean (.NoArgs .Trap) := by rw [← ho]; rfl
      simp only [hd, Std.bind_ok]
      refine WP.spec_mono (step_cont_spec prog i (.NoArgs .Trap) regs mem g1 ch hc hi hinv) ?_
      rintro r ⟨hinv1, heq, hg', hch'⟩
      rw [← heq, ← hch, ← hch', hg', hg1]
      exact ⟨hinv1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some x =>
      have hd : ((programOf prog).decode i.val).getD (.noArgs .trap) = Instr.toLean x := by
        rw [← ho]; rfl
      simp only [hd, Std.bind_ok]
      refine WP.spec_mono (step_cont_spec prog i x regs mem g1 ch hc hi hinv) ?_
      rintro r ⟨hinv1, heq, hg', hch'⟩
      rw [← heq, ← hch, ← hch', hg', hg1]
      exact ⟨hinv1, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    have hne : G.1 ≠ .cont := by rw [← hg]; simp [statusOf]
    rw [Spec.Pvm.finalState_ne _ _ _ _ hne]
    simp only [Std.bind_ok]
    refine WP.spec_mono (step_flag_spec prog i _ i g1 ch regs mem) ?_
    rintro r hr
    rw [hr]
    exact ⟨hinv, hg, rfl, hg1, by rw [hch, hg], rfl, rfl⟩

/-! ## $\Psi$ -/

/-- $\Psi_1$ through the cache of block costs: under `CacheOK`, `step_cached` gives `step`'s result
    (so `step_spec`'s post-condition) and a cache that still agrees with `block_cost`. -/
theorem step_cached_spec (prog : program.Program) (c : alloc.vec.Vec U64) (i : Usize) (gas : U64)
    (charged : Bool) (regs : Std.Array U64 13#usize) (mem : memory.Memory) (hcache : CacheOK prog c)
    (hc : prog.code.length + 25 ≤ Usize.max) (hi : i.val + 25 ≤ Usize.max)
    (hlen : 256 * (prog.code.length + 2) ≤ Usize.max) (h64 : 2 ^ 32 < Usize.max)
    (hinv : MemInv mem) :
    exec.step_cached prog c i gas charged regs mem ⦃ r =>
      CacheOK prog r.1.2 ∧
      MemInv r.2.2 ∧
      statusOf r.1.1.1 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).status ∧
      r.1.1.2.1.val = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).pc ∧
      r.1.1.2.2.1.val = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).gas.toNat ∧
      r.1.1.2.2.2 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).charged ∧
      regsOf r.2.1 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).regs ∧
      memoryOf r.2.2 = ((programOf prog).step i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).mem ⦄ := by
  obtain ⟨c', hc', heq⟩ := charge_gas_cached_eq prog c i gas charged hcache hc hlen
  have hstep : exec.step_cached prog c i gas charged regs mem =
      (do let (p, regs1, mem1) ← exec.step prog i gas charged regs mem; ok ((p, c'), regs1, mem1)) := by
    simp only [exec.step_cached, exec.step, heq, Std.bind_assoc, Std.bind_ok]
    rfl
  rw [hstep]
  refine WP.spec_bind (step_spec prog i gas charged regs mem hc hi hlen h64 hinv) ?_
  rintro ⟨p, regs1, mem1⟩ h
  exact (WP.spec_ok _).mpr ⟨hc', h⟩

theorem ofNat_val_toNat (g : U64) (x : UInt64) (h : g.val = x.toNat) : UInt64.ofNat g.val = x := by
  rw [h]; simp

/-- The run loop: from any index, over a program that parses from `p` with $\mathfrak{v}_{\text{blob}}$, it returns
    jam-lean's $\Psi$. -/
theorem run_loop_spec (prog : program.Program) (p : ByteArray) (hparse : PVM.Blob.parse? p = some (programOf prog))
    (hvb : (programOf prog).vBlob = true) (h64 : 2 ^ 32 < Usize.max)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (hinv : MemInv mem)
    (i : Usize) (gas : U64) (ch : Bool) :
    exec.run_loop prog.code prog.mask prog.jump_table regs mem i gas ch ⦃ r =>
      MemInv r.2.2.2.2.2 ∧
      statusOf r.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).status ∧
      r.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).pc ∧
      r.2.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).gas.toNat ∧
      r.2.2.2.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).charged ∧
      regsOf r.2.2.2.2.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).regs ∧
      memoryOf r.2.2.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).mem ⦄ := by
  unfold exec.run_loop
  rw [Spec.Pvm.psi_eq, Spec.Pvm.deblob_eq, hparse]
  simp only [hvb, Bool.true_and]
  have hp : ({ code := prog.code, mask := prog.mask, jump_table := prog.jump_table } :
      program.Program) = prog := rfl
  rw [hp]
  step with Refines.JamPvmBlob.v_inst_spec (programOf prog) prog.code prog.mask rfl rfl i as ⟨b, hb⟩
  rw [← hb]
  split
  · rename_i hb1
    have hd : PVM.deblob p i.val = some (programOf prog) := by
      rw [Spec.Pvm.deblob_eq, hparse]; simp [hvb, ← hb, hb1]
    obtain ⟨hc, hlen, hi⟩ := psi_bounds prog hd (by simp) h64
    have hil : i.val < prog.code.length := by
      have := Spec.Pvm.deblob_lt _ hd; simpa using this
    step with step_spec prog i gas ch regs mem hc (hi i hil) hlen h64 hinv as
      ⟨r, regs1, mem1, hinv1, hs, hpc, hg, hch, hregs, hmem⟩
    obtain ⟨s3, pc, g, ch'⟩ := r
    simp only at hs hpc hg hch
    have e2 : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).gas =
        UInt64.ofNat g.val := (ofNat_val_toNat g _ hg).symm
    cases s3
    case Cont =>
      have hcont : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs)
          (memoryOf mem)).status = .cont := by rw [← hs]; rfl
      show WP.spec (exec.run_loop prog.code prog.mask prog.jump_table regs1 mem1 pc g ch') _
      simp only [hcont]
      rw [← hpc, e2, ← hch, ← hregs, ← hmem]
      exact run_loop_spec prog p hparse hvb h64 regs1 mem1 hinv1 pc g ch'
    case Halt =>
      have h' : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs)
          (memoryOf mem)).status = .halt := by rw [← hs]; rfl
      show WP.spec (ok (exec.Status.Halt, 0#usize, g, false, regs1, mem1)) _
      simp only [h', WP.spec_ok]
      refine ⟨hinv1, ?_, ?_, ?_, ?_, hregs, hmem⟩ <;> simp [statusOf, e2]
    case Panic =>
      have h' : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs)
          (memoryOf mem)).status = .panic := by rw [← hs]; rfl
      show WP.spec (ok (exec.Status.Panic, 0#usize, g, false, regs1, mem1)) _
      simp only [h', WP.spec_ok]
      refine ⟨hinv1, ?_, ?_, ?_, ?_, hregs, hmem⟩ <;> simp [statusOf, e2]
    all_goals
      have hf := Spec.Pvm.step_exit_frame (programOf prog) i.val (regsOf regs) (memoryOf mem)
        (UInt64.ofNat gas.val) ch (by rw [← hs]; simp [statusOf])
    case Oog =>
      show WP.spec (ok (exec.Status.Oog, i, g, ch', regs1, mem1)) _
      rw [← hs]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hinv1, by simp, by simp, by rw [e2]; simp, hch, by rw [hregs, hf.1], by rw [hmem, hf.2]⟩
    case Fault a =>
      show WP.spec (ok (exec.Status.Fault a, i, g, ch', regs1, mem1)) _
      rw [← hs]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hinv1, by simp, by simp, by rw [e2]; simp, hch, by rw [hregs, hf.1], by rw [hmem, hf.2]⟩
    case Host a =>
      show WP.spec (ok (exec.Status.Host a, i, g, ch', regs1, mem1)) _
      rw [← hs]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hinv1, by simp, by simp, by rw [e2]; simp, hch, by rw [hregs, hf.1], by rw [hmem, hf.2]⟩
  · rename_i hb1
    simp only [Bool.not_eq_true] at hb1
    simp only [hb1, Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [statusOf]
termination_by PVM.runMeasure p i.val (UInt64.ofNat gas.val) ch
decreasing_by
  simp only at hpc hch
  rw [hpc, ← e2, hch]
  exact Spec.Pvm.step_measure_lt (hP := hd) (hs := hcont)

/-- The cached run loop: as `run_loop_spec`, from any cache that agrees with `block_cost`
    (`CacheOK`); the final cache still agrees with it. -/
theorem run_cached_loop_spec (prog : program.Program) (p : ByteArray) (hparse : PVM.Blob.parse? p = some (programOf prog))
    (hvb : (programOf prog).vBlob = true) (h64 : 2 ^ 32 < Usize.max)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (hinv : MemInv mem)
    (c : alloc.vec.Vec U64) (hcache : CacheOK prog c)
    (i : Usize) (gas : U64) (ch : Bool) :
    exec.run_cached_loop prog.code prog.mask prog.jump_table regs mem c i gas ch ⦃ r =>
      CacheOK prog r.2.2.2.2.1 ∧ MemInv r.2.2.2.2.2.2 ∧
      statusOf r.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).status ∧
      r.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).pc ∧
      r.2.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).gas.toNat ∧
      r.2.2.2.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).charged ∧
      regsOf r.2.2.2.2.2.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).regs ∧
      memoryOf r.2.2.2.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).mem ⦄ := by
  unfold exec.run_cached_loop
  rw [Spec.Pvm.psi_eq, Spec.Pvm.deblob_eq, hparse]
  simp only [hvb, Bool.true_and]
  have hp : ({ code := prog.code, mask := prog.mask, jump_table := prog.jump_table } :
      program.Program) = prog := rfl
  rw [hp]
  step with Refines.JamPvmBlob.v_inst_spec (programOf prog) prog.code prog.mask rfl rfl i as ⟨b, hb⟩
  rw [← hb]
  split
  · rename_i hb1
    have hd : PVM.deblob p i.val = some (programOf prog) := by
      rw [Spec.Pvm.deblob_eq, hparse]; simp [hvb, ← hb, hb1]
    obtain ⟨hc, hlen, hi⟩ := psi_bounds prog hd (by simp) h64
    have hil : i.val < prog.code.length := by
      have := Spec.Pvm.deblob_lt _ hd; simpa using this
    step with step_cached_spec prog c i gas ch regs mem hcache hc (hi i hil) hlen h64 hinv as
      ⟨r, regs1, mem1, hc1, hinv1, hs, hpc, hg, hch, hregs, hmem⟩
    obtain ⟨⟨s3, pc, g, ch'⟩, c1⟩ := r
    simp only at hs hpc hg hch
    have e2 : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).gas =
        UInt64.ofNat g.val := (ofNat_val_toNat g _ hg).symm
    cases s3
    case Cont =>
      have hcont : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs)
          (memoryOf mem)).status = .cont := by rw [← hs]; rfl
      show WP.spec (exec.run_cached_loop prog.code prog.mask prog.jump_table regs1 mem1 c1 pc g ch') _
      simp only [hcont]
      rw [← hpc, e2, ← hch, ← hregs, ← hmem]
      exact run_cached_loop_spec prog p hparse hvb h64 regs1 mem1 hinv1 c1 hc1 pc g ch'
    case Halt =>
      have h' : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs)
          (memoryOf mem)).status = .halt := by rw [← hs]; rfl
      show WP.spec (ok (exec.Status.Halt, 0#usize, g, false, c1, regs1, mem1)) _
      simp only [h', WP.spec_ok]
      refine ⟨hc1, hinv1, ?_, ?_, ?_, ?_, hregs, hmem⟩ <;> simp [statusOf, e2]
    case Panic =>
      have h' : ((programOf prog).step i.val (UInt64.ofNat gas.val) ch (regsOf regs)
          (memoryOf mem)).status = .panic := by rw [← hs]; rfl
      show WP.spec (ok (exec.Status.Panic, 0#usize, g, false, c1, regs1, mem1)) _
      simp only [h', WP.spec_ok]
      refine ⟨hc1, hinv1, ?_, ?_, ?_, ?_, hregs, hmem⟩ <;> simp [statusOf, e2]
    all_goals
      have hf := Spec.Pvm.step_exit_frame (programOf prog) i.val (regsOf regs) (memoryOf mem)
        (UInt64.ofNat gas.val) ch (by rw [← hs]; simp [statusOf])
    case Oog =>
      show WP.spec (ok (exec.Status.Oog, i, g, ch', c1, regs1, mem1)) _
      rw [← hs]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hc1, hinv1, by simp, by simp, by rw [e2]; simp, hch, by rw [hregs, hf.1], by rw [hmem, hf.2]⟩
    case Fault a =>
      show WP.spec (ok (exec.Status.Fault a, i, g, ch', c1, regs1, mem1)) _
      rw [← hs]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hc1, hinv1, by simp, by simp, by rw [e2]; simp, hch, by rw [hregs, hf.1], by rw [hmem, hf.2]⟩
    case Host a =>
      show WP.spec (ok (exec.Status.Host a, i, g, ch', c1, regs1, mem1)) _
      rw [← hs]
      simp only [statusOf, WP.spec_ok]
      exact ⟨hc1, hinv1, by simp, by simp, by rw [e2]; simp, hch, by rw [hregs, hf.1], by rw [hmem, hf.2]⟩
  · rename_i hb1
    simp only [Bool.not_eq_true] at hb1
    simp only [hb1, Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨hcache, hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [statusOf]
termination_by PVM.runMeasure p i.val (UInt64.ofNat gas.val) ch
decreasing_by
  simp only at hpc hch
  rw [hpc, ← e2, hch]
  exact Spec.Pvm.step_measure_lt (hP := hd) (hs := hcont)


/-- $\Psi$ through the cache of block costs: as `run_spec`, from any cache that agrees with
    `block_cost`; the final cache still agrees with it. -/
theorem run_cached_spec (prog : program.Program) (p : ByteArray) (hparse : PVM.Blob.parse? p = some (programOf prog))
    (hvb : (programOf prog).vBlob = true) (h64 : 2 ^ 32 < Usize.max)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (hinv : MemInv mem)
    (c : alloc.vec.Vec U64) (hcache : CacheOK prog c) (i : Usize) (gas : U64) (ch : Bool) :
    exec.run_cached prog c i gas ch regs mem ⦃ r =>
      MemInv r.2.2 ∧
      statusOf r.1.1.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).status ∧
      r.1.1.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).pc ∧
      r.1.1.2.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).gas.toNat ∧
      r.1.1.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).charged ∧
      regsOf r.2.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).regs ∧
      memoryOf r.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).mem ∧
      CacheOK prog r.1.2 ⦄ := by
  unfold exec.run_cached
  step with run_cached_loop_spec prog p hparse hvb h64 regs mem hinv c hcache i gas ch
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption⟩

theorem programOf_as_program (prog : program.Program) (b : program.ProgramBuf)
    (h1 : prog.code.val = b.code.val) (h2 : prog.mask.val = b.mask.val)
    (h3 : prog.jump_table.val = b.jump_table.val) : programOf prog = Bridge.Pvm.programBufOf b := by
  simp [programOf, Bridge.Pvm.programBufOf, byteArray, h1, h2, h3, alloc.vec.Vec.deref]

theorem run_spec (prog : program.Program) (p : ByteArray) (hparse : PVM.Blob.parse? p = some (programOf prog))
    (hvb : (programOf prog).vBlob = true) (h64 : 2 ^ 32 < Usize.max)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory) (hinv : MemInv mem)
    (i : Usize) (gas : U64) (ch : Bool) :
    exec.run prog i gas ch regs mem ⦃ r =>
      MemInv r.2.2 ∧
      statusOf r.1.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).status ∧
      r.1.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).pc ∧
      r.1.2.2.1.val = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).gas.toNat ∧
      r.1.2.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).charged ∧
      regsOf r.2.1 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).regs ∧
      memoryOf r.2.2 = (PVM.psi p i.val (UInt64.ofNat gas.val) ch (regsOf regs) (memoryOf mem)).mem ⦄ := by
  unfold exec.run
  step with run_loop_spec prog p hparse hvb h64 regs mem hinv i gas ch
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption⟩

/-- P2: $\Psi$ (GP §A.1). For every blob, index, gas, flag, registers and memory, `psi` returns (it terminates
    and does not panic) jam-lean's $\Psi$, component by component. Hypotheses: a 64-bit `usize` (`h64`) and
    the memory invariant (`hinv`, established by every memory built through the API). -/
theorem psi_spec (p : Slice U8) (i : Usize) (gas : U64) (charged : Bool)
    (regs : Std.Array U64 13#usize) (mem : memory.Memory)
    (h64 : 2 ^ 32 < Usize.max) (hinv : MemInv mem) :
    exec.psi p i gas charged regs mem ⦃ r =>
      MemInv r.2.2 ∧
      statusOf r.1.1 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).status ∧
      r.1.2.1.val = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).pc ∧
      r.1.2.2.1.val = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).gas.toNat ∧
      r.1.2.2.2 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).charged ∧
      regsOf r.2.1 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).regs ∧
      memoryOf r.2.2 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        (memoryOf mem)).mem ⦄ := by
  unfold exec.psi
  step with Refines.JamPvmBlob.parse_spec p as ⟨o, ho⟩
  cases o with
  | none =>
    rw [Spec.Pvm.psi_eq, Spec.Pvm.deblob_eq, ← ho]
    simp only [Option.map_none, WP.spec_ok]
    refine ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [statusOf]
  | some b =>
    dsimp only
    step with as_program_spec as ⟨prog, h1, h2, h3⟩
    have hP := programOf_as_program prog b h1 h2 h3
    have hparse : PVM.Blob.parse? (byteArray p) = some (programOf prog) := by
      rw [← ho, hP]; rfl
    step with Refines.JamPvmBlob.v_blob_spec (programOf prog) prog.code prog.mask rfl rfl as ⟨vb, hvb⟩
    split
    · rename_i hvb1
      exact run_spec prog (byteArray p) hparse (by rw [← hvb, hvb1]) h64 regs mem hinv i gas charged
    · rename_i hvb1
      rw [Spec.Pvm.psi_eq, Spec.Pvm.deblob_eq, hparse]
      have : (programOf prog).vBlob = false := by rw [← hvb]; simpa using hvb1
      simp only [this, Bool.false_and, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [statusOf]

/-! ## Non-vacuity: Ψ from the empty memory -/

/-- `psi_spec` applied to the empty memory (`Memory::empty()`, which establishes `MemInv` by
    `empty_spec`): for every blob, index, gas, flag and registers, `psi` from the empty memory returns
    jam-lean's Ψ from `PVM.Memory.empty`. The only remaining hypothesis is `h64`. -/
theorem psi_empty (p : Slice U8) (i : Usize) (gas : U64) (charged : Bool)
    (regs : Std.Array U64 13#usize) (h64 : 2 ^ 32 < Usize.max) :
    (do let mem ← memory.Memory.empty; exec.psi p i gas charged regs mem) ⦃ r =>
      MemInv r.2.2 ∧
      statusOf r.1.1 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        PVM.Memory.empty).status ∧
      r.1.2.1.val = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        PVM.Memory.empty).pc ∧
      r.1.2.2.1.val = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        PVM.Memory.empty).gas.toNat ∧
      r.1.2.2.2 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        PVM.Memory.empty).charged ∧
      regsOf r.2.1 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        PVM.Memory.empty).regs ∧
      memoryOf r.2.2 = (PVM.psi (byteArray p) i.val (UInt64.ofNat gas.val) charged (regsOf regs)
        PVM.Memory.empty).mem ⦄ := by
  step with empty_spec as ⟨mem, hinv, hm⟩
  have := psi_spec p i gas charged regs mem h64 hinv
  rw [hm] at this
  exact this

end Refines.JamPvm
