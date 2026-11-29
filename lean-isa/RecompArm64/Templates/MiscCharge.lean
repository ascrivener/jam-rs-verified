import RecompArm64.Templates.MiscStubs

/-!
# The charge sequence at assembly level (group 2d)

`charge_ok`: from the charging entry of index `i` (`AtPvm … false …`), the sequence
`X13 := cost ; CMP X19, X13 ; B.LO oog ; SUB X19, X19, X13 ; jump L_i ;
 oog: X13 := 3 ; X14 := 0 ; X15 := i ; jump exit`
reaches `AtPvm i (ϱ − cost) true` when `cost ≤ ϱ`, and `AtExit ⟨∞, i, ϱ, ⊥, φ, μ⟩` otherwise,
given the exit stub's contract `ExitOK`. The two jumps are abstracted as `JumpOK` (one `B` when
near, the far form otherwise). Kernel-only.
-/

namespace Recomp.Arm64.Misc

open Recomp.Arm64 RecompilerCore

theorem run_succ' (k : Nat) (s : ArmState) :
    target.isa.run (k + 1) s = stepi (target.isa.run k s) := by
  rw [run_add, run_one]

theorem seg_snoc {L : Layout} {s : ArmState} {k : Nat} (h : Segment target L s k)
    (hpc : read_pc (target.isa.run k s) ≠ L.exitAddr)
    (hf : ∀ b, read_mem b (stepi (target.isa.run k s)) = read_mem b (target.isa.run k s)) :
    Segment target L s (k + 1) :=
  Segment.trans h (seg_one hpc (fun b _ => hf b))

/-- The jump code at `a` (in the code of `s0`) runs `n` steps from any state at `a` with that
    code to `t`, changing only the pc, X16 and X17. -/
def JumpOK (s0 : ArmState) (a t : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ ∀ s, read_pc s = a → read_err s = StateError.None →
    (∀ x, fetch_inst x s = fetch_inst x s0) →
    (∀ k, k < n → read_pc (target.isa.run k s) = a + BitVec.ofNat 64 (4 * k)) ∧
    (∀ k, k ≤ n → Frame s (target.isa.run k s)) ∧
    read_pc (target.isa.run n s) = t ∧
    (∀ q, q ≠ X 16 → q ≠ X 17 → read_gpr 64 q (target.isa.run n s) = read_gpr 64 q s)

/-- `B` by a word offset (imm26). -/
def bImm (imm26 : BitVec 26) : ArmInst :=
  .BR (.Uncond_branch_imm { op := 0#1, imm26 := imm26 })

theorem exec_bImm (s : ArmState) (f : BitVec 26) :
    exec_inst (bImm f) s = write_pc (read_pc s + BitVec.signExtend 64 (f ++ 0b00#2)) s := by
  simp only [bImm, exec_inst, BR.exec_uncond_branch_imm, BR.Uncond_branch_imm_inst.branch_taken_pc]
  simp

/-- `B.cond` by a word offset (imm19). -/
def bCond (cond : BitVec 4) (imm19 : BitVec 19) : ArmInst :=
  .BR (.Cond_branch_imm { imm19 := imm19, o0 := 0#1, cond := cond })

theorem exec_bCond (s : ArmState) (cond : BitVec 4) (imm19 : BitVec 19) :
    exec_inst (bCond cond imm19) s =
      write_pc (if ConditionHolds cond s then read_pc s + (imm19 ++ 0b00#2).signExtend 64
        else read_pc s + 4#64) s := by
  simp only [bCond, exec_inst, BR.exec_cond_branch_imm]
  have : BR.Cond_branch_imm_inst.condition_holds { imm19 := imm19, o0 := 0#1, cond := cond } s =
      ConditionHolds cond s := rfl
  simp only [this, BR.Cond_branch_imm_inst.branch_taken_pc]
  split <;> rfl

/-- **The near jump**: one `B` whose offset reaches `t`. -/
theorem jumpOK_near (s0 : ArmState) (a t : BitVec 64) (f : BitVec 26)
    (hasm : AsmAt s0 a [bImm f]) (hf : BitVec.signExtend 64 (f ++ 0b00#2) = t - a) :
    JumpOK s0 a t 1 := by
  refine ⟨by decide, fun s hpc herr hfe => ?_⟩
  have hs : stepi s = write_pc t s := by
    rw [step_asm (asm_fetch hasm hfe) hpc herr, exec_bImm, hpc, hf]
    congr 1; rw [BitVec.add_comm, BitVec.sub_add_cancel]
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun q _ _ => ?_⟩
  · obtain rfl : k = 0 := by omega
    rw [run_zero, hpc]; simp
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact Frame.refl s
    · rw [run_one, hs]; exact Frame.write_pc _ _
  · rw [run_one, hs, read_pc_write_pc]
  · rw [run_one, hs, read_gpr_write_pc]

/-- The charge sequence up to its first jump. -/
def chargeHead (c : BitVec 64) (bw : BitVec 19) : List ArmInst :=
  [movz (X 13) 0 (c.extractLsb' 0 16), movk (X 13) 1 (c.extractLsb' 16 16),
   movk (X 13) 2 (c.extractLsb' 32 16), movk (X 13) 3 (c.extractLsb' 48 16),
   cmpReg (X 19) (X 13), bCond 3#4 bw, subReg (X 19) (X 19) (X 13)]

/-- The out-of-gas path up to its jump: X13 := 3 (∞), X14 := 0, X15 := ı. -/
def chargeOog (i : Nat) : List ArmInst :=
  [movz (X 13) 0 3#16, movz (X 14) 0 0#16, movz (X 15) 0 ((BitVec.ofNat 64 i).extractLsb' 0 16),
   movk (X 15) 1 ((BitVec.ofNat 64 i).extractLsb' 16 16)]

theorem half_install (i : Nat) (hi : i < 2 ^ 32) :
    BitVec.partInstall 16 16 ((BitVec.ofNat 64 i).extractLsb' 16 16)
      (BitVec.partInstall 0 16 ((BitVec.ofNat 64 i).extractLsb' 0 16) 0#64) = BitVec.ofNat 64 i := by
  have h := partInstall4 (BitVec.ofNat 64 i)
  have e32 : (BitVec.ofNat 64 i).extractLsb' 32 16 = 0#16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have e48 : (BitVec.ofNat 64 i).extractLsb' 48 16 = 0#16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  rw [e32, e48] at h
  conv => rhs; rw [← h]
  generalize (BitVec.ofNat 64 i).extractLsb' 16 16 = hi16
  generalize (BitVec.ofNat 64 i).extractLsb' 0 16 = lo16
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  by_cases h1 : j < 16 <;> by_cases h2 : j < 32 <;> by_cases h3 : j < 48 <;> simp [h1, h2, h3, hj] <;>
    first | omega | (intro; omega) |
      simp [BitVec.getLsbD_of_ge lo16 j (by omega), BitVec.getLsbD_of_ge hi16 (j - 16) (by omega)]

theorem ult_ofNat (g : UInt64) (cost : Nat) (hc : cost < 2 ^ 64) :
    g.toBitVec.ult (BitVec.ofNat 64 cost) = decide (g.toNat < cost) := by
  simp [BitVec.ult]; omega

/-- The six steps every charge run starts with: the cost into X13, `CMP X19, X13`, `B.LO`. -/
theorem charge_prefix (L : Layout) (a : BitVec 64) (cost : Nat) (hcost : cost < 2 ^ 64)
    (jl : Nat) (bw : BitVec 19) (hbw : (bw ++ 0b00#2).signExtend 64 = BitVec.ofNat 64 (8 + 4 * jl))
    (s : ArmState) (gas : UInt64) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    (hasm : AsmAt s a (chargeHead (BitVec.ofNat 64 cost) bw))
    (hg : read_gpr 64 (X 19) s = gas.toBitVec)
    (hx : ∀ k, k < 6 → a + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    let s6 := target.isa.run 6 s
    Segment target L s 6 ∧ Frame s s6 ∧
    (∀ q, q ≠ X 13 → read_gpr 64 q s6 = read_gpr 64 q s) ∧
    read_gpr 64 (X 13) s6 = BitVec.ofNat 64 cost ∧
    read_pc s6 = (if gas.toNat < cost then a + BitVec.ofNat 64 (28 + 4 * jl)
      else a + BitVec.ofNat 64 (4 * 6)) := by
  set c := BitVec.ofNat 64 cost
  have h13 : (X 13 : BitVec 5) ≠ 31#5 := by decide
  -- step 1..4: MOVZ, MOVK×3 into X13
  have r1 := regWrite_movz s _ h13 0 (c.extractLsb' 0 16)
  rw [← step_asm hasm hpc herr] at r1
  change RegWrite s (target.isa.run 1 s) _ _ at r1
  have pc1 : read_pc (target.isa.run 1 s) = a + BitVec.ofNat 64 (4 * 1) := by rw [r1.2.1, hpc]
  have f1 := r1.1
  have r2 := regWrite_movk (target.isa.run 1 s) _ h13 1 (c.extractLsb' 16 16)
  rw [← step_asm (asm_fetch (asm_drop hasm 1) f1.1) pc1 (f1.2.2.trans herr),
    ← run_succ'] at r2
  have pc2 : read_pc (target.isa.run 2 s) = a + BitVec.ofNat 64 (4 * 2) := by
    rw [r2.2.1, pc1, pc4]
  have f2 := f1.trans r2.1
  have r3 := regWrite_movk (target.isa.run 2 s) _ h13 2 (c.extractLsb' 32 16)
  rw [← step_asm (asm_fetch (asm_drop hasm 2) f2.1) pc2 (f2.2.2.trans herr),
    ← run_succ'] at r3
  have pc3 : read_pc (target.isa.run 3 s) = a + BitVec.ofNat 64 (4 * 3) := by
    rw [r3.2.1, pc2, pc4]
  have f3 := f2.trans r3.1
  have r4 := regWrite_movk (target.isa.run 3 s) _ h13 3 (c.extractLsb' 48 16)
  rw [← step_asm (asm_fetch (asm_drop hasm 3) f3.1) pc3 (f3.2.2.trans herr),
    ← run_succ'] at r4
  have pc4' : read_pc (target.isa.run 4 s) = a + BitVec.ofNat 64 (4 * 4) := by
    rw [r4.2.1, pc3, pc4]
  have f4 := f3.trans r4.1
  have g4 : ∀ q, q ≠ X 13 → read_gpr 64 q (target.isa.run 4 s) = read_gpr 64 q s := fun q hq => by
    rw [r4.2.2, if_neg hq, r3.2.2, if_neg hq, r2.2.2, if_neg hq, r1.2.2, if_neg hq]
  have c4 : read_gpr 64 (X 13) (target.isa.run 4 s) = c := by
    rw [r4.2.2, if_pos rfl, r3.2.2, if_pos rfl, r2.2.2, if_pos rfl, r1.2.2, if_pos rfl]
    exact partInstall4 c
  -- step 5: CMP X19, X13
  have r5 := exec_cmpReg (target.isa.run 4 s) (X 19) (X 13) (by decide) h13
  rw [← step_asm (asm_fetch (asm_drop hasm 4) f4.1) pc4' (f4.2.2.trans herr), ← run_succ'] at r5
  have pc5 : read_pc (target.isa.run 5 s) = a + BitVec.ofNat 64 (4 * 5) := by
    rw [r5.2.1, pc4', pc4]
  have f5 := f4.trans r5.1
  have cf : CmpFlags (target.isa.run 5 s) gas.toBitVec c := by
    obtain ⟨-, -, -, hn, hz, hc, hv⟩ := r5
    rw [g4 _ (by decide), hg, c4] at hn hz hc hv
    exact ⟨hn, hz, hc, hv⟩
  -- step 6: B.LO
  have e6 : target.isa.run 6 s = write_pc (if gas.toNat < cost then
      a + BitVec.ofNat 64 (28 + 4 * jl) else a + BitVec.ofNat 64 (4 * 6)) (target.isa.run 5 s) := by
    rw [run_succ', step_asm (asm_fetch (asm_drop hasm 5) f5.1) pc5 (f5.2.2.trans herr), exec_bCond,
      cond_cc, cmpFlags_ult cf, ult_ofNat gas cost hcost, pc5, hbw]
    congr 1
    by_cases hlt : gas.toNat < cost
    · simp only [hlt, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    · simp only [hlt, decide_false, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      rw [pc4]
  have f6 : Frame (target.isa.run 5 s) (target.isa.run 6 s) := by rw [e6]; exact Frame.write_pc _ _
  refine ⟨?_, f5.trans f6, fun q hq => ?_, ?_, by rw [e6, read_pc_write_pc]⟩
  · have S : ∀ k, k ≤ 5 → Segment target L s (k + 1) := by
      intro k hk
      induction k with
      | zero =>
        exact seg_snoc (Segment.zero (T := target) (L := L) s)
          (by rw [run_zero, hpc]; simpa using hx 0 (by decide)) (fun b => r1.1.2.1 b)
      | succ k ih =>
        refine seg_snoc (ih (by omega)) ?_ (fun b => ?_)
        · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
          · rw [pc1]; exact hx 1 (by decide)
          · rw [pc2]; exact hx 2 (by decide)
          · rw [pc3]; exact hx 3 (by decide)
          · rw [pc4']; exact hx 4 (by decide)
          · rw [pc5]; exact hx 5 (by decide)
        · rw [← run_succ']
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
          · exact r2.1.2.1 b
          · exact r3.1.2.1 b
          · exact r4.1.2.1 b
          · exact r5.1.2.1 b
          · exact f6.2.1 b
    exact S 5 (by decide)
  · rw [e6, read_gpr_write_pc, r5.2.2.1, g4 q hq]
  · rw [e6, read_gpr_write_pc, r5.2.2.1, c4]

end Recomp.Arm64.Misc
