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

theorem gas_sub (gas : UInt64) (cost : Nat) (hcost : cost < 2 ^ 64) (hle : cost ≤ gas.toNat) :
    gas.toBitVec - BitVec.ofNat 64 cost = (UInt64.ofNat (gas.toNat - cost)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := gas.toNat_lt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt hcost]
  omega

/-- **The charge sequence at assembly level.** -/
theorem charge_ok (L : Layout) (i cost : Nat) (hcost : cost < 2 ^ 64) (hi : i < 2 ^ 32)
    (jl : Nat) (bw : BitVec 19) (hbw : (bw ++ 0b00#2).signExtend 64 = BitVec.ofNat 64 (8 + 4 * jl))
    (e : BitVec 64) (hE : ExitOK L e)
    (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory)
    (hat : AtPvm target L s i gas false φ μ)
    (hasmH : AsmAt s (L.entryC i) (chargeHead (BitVec.ofNat 64 cost) bw))
    (hJ1 : JumpOK s (L.entryC i + BitVec.ofNat 64 (4 * 7)) (L.entryL i) jl)
    (hasmO : AsmAt s (L.entryC i + BitVec.ofNat 64 (28 + 4 * jl)) (chargeOog i))
    (hJ2 : JumpOK s (L.entryC i + BitVec.ofNat 64 (28 + 4 * jl + 16)) e jl)
    (hx : ∀ k, k < 11 + 2 * jl → L.entryC i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∃ n, 0 < n ∧ Segment target L s n ∧
      (cost ≤ gas.toNat →
        AtPvm target L (target.isa.run n s) i (UInt64.ofNat (gas.toNat - cost)) true φ μ) ∧
      (gas.toNat < cost → AtExit target L (target.isa.run n s) ⟨.oog, i, gas, false, φ, μ⟩) := by
  obtain ⟨hF, hpc, hgas, hR, hM⟩ := hat
  set a := L.entryC i
  replace hpc : read_pc s = a := hpc
  replace hgas : read_gpr 64 (X 19) s = gas.toBitVec := hgas
  have herr : read_err s = StateError.None := hF.2.2.2.2.2.2.2
  obtain ⟨S6, F6, G6, C6, P6⟩ := charge_prefix L a cost hcost jl bw hbw s gas hpc herr hasmH hgas
    (fun k hk => hx k (by omega))
  set s6 := target.isa.run 6 s
  by_cases hle : cost ≤ gas.toNat
  · -- enough gas: SUB, then jump to the no-charge entry
    have hnlt : ¬ gas.toNat < cost := by omega
    rw [if_neg hnlt] at P6
    have r7 := exec_subReg s6 (X 19) (X 19) (X 13) (by decide) (by decide) (by decide)
    rw [← step_asm (asm_fetch (asm_drop hasmH 6) F6.1) P6 (F6.2.2.trans herr), ← run_succ'] at r7
    set s7 := target.isa.run 7 s
    have pc7 : read_pc s7 = a + BitVec.ofNat 64 (4 * 7) := by rw [r7.2.1, P6, pc4]
    have F7 := F6.trans r7.1
    obtain ⟨-, hj⟩ := hJ1
    obtain ⟨jp, jf, jt, jg⟩ := hj s7 pc7 (F7.2.2.trans herr) F7.1
    refine ⟨7 + jl, by omega, ?_, fun _ => ?_, fun h => absurd h hnlt⟩
    · refine Segment.trans (seg_snoc S6 (by rw [P6]; exact hx 6 (by omega)) r7.1.2.1) ?_
      refine seg_of_store_run jp (fun k hk b _ => (jf k hk).2.1 b) (fun k hk => ?_)
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 7) + BitVec.ofNat 64 (4 * k) =
        BitVec.ofNat 64 (4 * (7 + k)) by apply BitVec.eq_of_toNat_eq; simp; omega]
      exact hx (7 + k) (by omega)
    rw [run_add]
    set sE := target.isa.run jl s7
    have FE : Frame s sE := F7.trans (jf jl (Nat.le_refl _))
    have gE : ∀ q, q ≠ X 16 → q ≠ X 17 → q ≠ X 19 → q ≠ X 13 →
        read_gpr 64 q sE = read_gpr 64 q s := fun q h16 h17 h19 h13 => by
      rw [jg q h16 h17, r7.2.2, if_neg h19, G6 q h13]
    refine ⟨fixed_frame FE (fun r h1 h2 => gE r ?_ ?_ ?_ ?_ ) hF, jt, ?_, fun k => ?_,
      memRel_frame FE hM⟩
    all_goals try (intro e; subst e; simp [X] at *)
    · show read_gpr 64 (X 19) sE = _
      rw [jg _ (by decide) (by decide), r7.2.2, if_pos rfl, G6 _ (by decide), hgas, C6,
        gas_sub gas cost hcost hle]
    · show read_gpr 64 (regMap k) sE = _
      have hk := regMap_lt k
      rw [gE _ (fun e => by rw [e] at hk; simp [X] at hk) (fun e => by rw [e] at hk; simp [X] at hk)
        (fun e => by rw [e] at hk; simp [X] at hk) (fun e => by rw [e] at hk; simp [X] at hk)]
      exact hR k
  · -- out of gas: X13 := 3, X14 := 0, X15 := ı, jump to the exit stub
    have hlt : gas.toNat < cost := by omega
    rw [if_pos hlt] at P6
    have ao := asm_fetch hasmO F6.1
    have q0 : a + BitVec.ofNat 64 (28 + 4 * jl) = a + BitVec.ofNat 64 (4 * (7 + jl)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    -- step 7: X13 := 3
    have r7 := exec_movz0 s6 (X 13) (by decide) 3#16
    rw [← step_asm ao P6 (F6.2.2.trans herr), ← run_succ'] at r7
    have F7 := F6.trans r7.1
    have pc7 : read_pc (target.isa.run 7 s) = a + BitVec.ofNat 64 (28 + 4 * jl) + 4#64 := by
      rw [r7.2.1, P6]
    -- step 8: X14 := 0
    have r8 := exec_movz0 (target.isa.run 7 s) (X 14) (by decide) 0#16
    rw [← step_asm (asm_fetch ao.tail r7.1.1) pc7 (F7.2.2.trans herr), ← run_succ'] at r8
    have F8 := F7.trans r8.1
    have pc8 : read_pc (target.isa.run 8 s) = a + BitVec.ofNat 64 (28 + 4 * jl) + 4#64 + 4#64 := by
      rw [r8.2.1, pc7]
    -- step 9: X15 := ı (low half)
    have r9 := regWrite_movz (target.isa.run 8 s) (X 15) (by decide) 0
      ((BitVec.ofNat 64 i).extractLsb' 0 16)
    rw [← step_asm (asm_fetch ao.tail.tail (fun x => (r8.1.1 x).trans (r7.1.1 x))) pc8
      (F8.2.2.trans herr), ← run_succ'] at r9
    have F9 := F8.trans r9.1
    have pc9 : read_pc (target.isa.run 9 s) =
        a + BitVec.ofNat 64 (28 + 4 * jl) + 4#64 + 4#64 + 4#64 := by
      rw [r9.2.1, pc8]
    -- step 10: X15 high half
    have r10 := regWrite_movk (target.isa.run 9 s) (X 15) (by decide) 1
      ((BitVec.ofNat 64 i).extractLsb' 16 16)
    rw [← step_asm (asm_fetch ao.tail.tail.tail
      (fun x => (r9.1.1 x).trans ((r8.1.1 x).trans (r7.1.1 x)))) pc9
      (F9.2.2.trans herr), ← run_succ'] at r10
    have F10 := F9.trans r10.1
    have pc10 : read_pc (target.isa.run 10 s) = a + BitVec.ofNat 64 (28 + 4 * jl + 16) := by
      rw [r10.2.1, pc9, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp
    -- the jump
    obtain ⟨-, hj⟩ := hJ2
    obtain ⟨jp, jf, jt, jg⟩ := hj (target.isa.run 10 s) pc10 (F10.2.2.trans herr) F10.1
    set sJ := target.isa.run jl (target.isa.run 10 s)
    have FJ : Frame s sJ := F10.trans (jf jl (Nat.le_refl _))
    have gJ : ∀ q, q ≠ X 16 → q ≠ X 17 → q ≠ X 13 → q ≠ X 14 → q ≠ X 15 →
        read_gpr 64 q sJ = read_gpr 64 q s := fun q h16 h17 h13 h14 h15 => by
      rw [jg q h16 h17, r10.2.2, if_neg h15, r9.2.2, if_neg h15, r8.2.2, if_neg h14, r7.2.2,
        if_neg h13, G6 q h13]
    have ne : ∀ (q r : BitVec 5), q.toNat < 13 ∨ 18 < q.toNat → 13 ≤ r.toNat → r.toNat ≤ 17 → q ≠ r :=
      fun q r hq h1 h2 e => by subst e; omega
    obtain ⟨m, hm, hseg, hexit⟩ := hE sJ ⟨.oog, i, gas, false, φ, μ⟩ jt
      (fixed_frame FJ (fun r h1 h2 => gJ r (ne r _ (by omega) (by decide) (by decide))
        (ne r _ (by omega) (by decide) (by decide)) (ne r _ (by omega) (by decide) (by decide))
        (ne r _ (by omega) (by decide) (by decide)) (ne r _ (by omega) (by decide) (by decide))) hF)
      (fun k => by
        show read_gpr 64 (regMap k) sJ = _
        have hk := regMap_lt k
        rw [gJ _ (ne _ _ (by omega) (by decide) (by decide)) (ne _ _ (by omega) (by decide) (by decide))
          (ne _ _ (by omega) (by decide) (by decide)) (ne _ _ (by omega) (by decide) (by decide))
          (ne _ _ (by omega) (by decide) (by decide))]
        exact hR k)
      (memRel_frame FJ hM)
      (by show read_gpr 64 (X 19) sJ = _
          rw [gJ _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgas)
      (by rw [jg _ (by decide) (by decide), r10.2.2, if_neg (by decide), r9.2.2, if_neg (by decide),
            r8.2.2, if_neg (by decide), r7.2.2, if_pos rfl]; rfl)
      (by rw [jg _ (by decide) (by decide), r10.2.2, if_neg (by decide), r9.2.2, if_neg (by decide),
            r8.2.2, if_pos rfl]; rfl)
      (by rw [jg _ (by decide) (by decide), r10.2.2, if_pos rfl, r9.2.2, if_pos rfl]
          exact half_install i hi)
      rfl
    refine ⟨10 + jl + m, by omega, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
    · refine Segment.trans (Segment.trans ?_ ?_) (by rw [run_add]; exact hseg)
      · refine seg_snoc (seg_snoc (seg_snoc (seg_snoc S6 ?_ r7.1.2.1) ?_ r8.1.2.1) ?_ r9.1.2.1) ?_
          r10.1.2.1
        · rw [P6, q0]; exact hx _ (by omega)
        · rw [pc7, q0, pc4]; exact hx _ (by omega)
        · rw [pc8, q0, pc4, pc4]; exact hx _ (by omega)
        · rw [pc9, q0, pc4, pc4, pc4]; exact hx _ (by omega)
      · refine seg_of_store_run jp (fun k hk b _ => (jf k hk).2.1 b) (fun k hk => ?_)
        rw [BitVec.add_assoc, show BitVec.ofNat 64 (28 + 4 * jl + 16) + BitVec.ofNat 64 (4 * k) =
          BitVec.ofNat 64 (4 * (11 + jl + k)) by apply BitVec.eq_of_toNat_eq; simp; omega]
        exact hx _ (by omega)
    · rw [run_add, run_add]; exact hexit

/-! ## The far jump at assembly level -/

/-- `ADR X16, #0`. -/
def adr16 : ArmInst :=
  .DPI (.PC_rel_addressing { op := 0#1, immlo := 0#2, immhi := 0#19, Rd := X 16 })

theorem exec_adr16 (s : ArmState) :
    RegWrite s (exec_inst adr16 s) (X 16) (read_pc s) := by
  have : exec_inst adr16 s = write_pc (read_pc s + 4#64) (write_gpr 64 (X 16) (read_pc s) s) := by
    simp [adr16, exec_inst, DPI.exec_pc_rel_addressing, write_gpr_zr, X]
  rw [this]
  refine ⟨frame_pc_gpr _ _ _, ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

/-- The far jump by offset `d`: `ADR X16, #0 ; X17 := d ; ADD X16, X16, X17 ; BR X16`. -/
def farAsm (d : BitVec 64) : List ArmInst :=
  [adr16, movz (X 17) 0 (d.extractLsb' 0 16), movk (X 17) 1 (d.extractLsb' 16 16),
   movk (X 17) 2 (d.extractLsb' 32 16), movk (X 17) 3 (d.extractLsb' 48 16),
   addReg (X 16) (X 16) (X 17), brReg (X 16)]

/-- **The far jump**: seven steps to `t`, from anywhere. -/
theorem jumpOK_far (s0 : ArmState) (a t : BitVec 64) (hasm : AsmAt s0 a (farAsm (t - a))) :
    JumpOK s0 a t 7 := by
  refine ⟨by decide, fun s hpc herr hfe => ?_⟩
  have ha := asm_fetch hasm hfe
  set d := t - a
  have h16 : (X 16 : BitVec 5) ≠ 31#5 := by decide
  have h17 : (X 17 : BitVec 5) ≠ 31#5 := by decide
  -- 1: ADR
  have r1 := exec_adr16 s
  rw [← step_asm ha hpc herr] at r1
  change RegWrite s (target.isa.run 1 s) _ _ at r1
  have pc1 : read_pc (target.isa.run 1 s) = a + BitVec.ofNat 64 (4 * 1) := by rw [r1.2.1, hpc]
  have f1 := r1.1
  -- 2..5: X17 := d
  have r2 := regWrite_movz (target.isa.run 1 s) (X 17) h17 0 (d.extractLsb' 0 16)
  rw [← step_asm (asm_fetch (asm_drop ha 1) f1.1) pc1 (f1.2.2.trans herr), ← run_succ'] at r2
  have pc2 : read_pc (target.isa.run 2 s) = a + BitVec.ofNat 64 (4 * 2) := by rw [r2.2.1, pc1, pc4]
  have f2 := f1.trans r2.1
  have r3 := regWrite_movk (target.isa.run 2 s) (X 17) h17 1 (d.extractLsb' 16 16)
  rw [← step_asm (asm_fetch (asm_drop ha 2) f2.1) pc2 (f2.2.2.trans herr), ← run_succ'] at r3
  have pc3 : read_pc (target.isa.run 3 s) = a + BitVec.ofNat 64 (4 * 3) := by rw [r3.2.1, pc2, pc4]
  have f3 := f2.trans r3.1
  have r4 := regWrite_movk (target.isa.run 3 s) (X 17) h17 2 (d.extractLsb' 32 16)
  rw [← step_asm (asm_fetch (asm_drop ha 3) f3.1) pc3 (f3.2.2.trans herr), ← run_succ'] at r4
  have pc4' : read_pc (target.isa.run 4 s) = a + BitVec.ofNat 64 (4 * 4) := by rw [r4.2.1, pc3, pc4]
  have f4 := f3.trans r4.1
  have r5 := regWrite_movk (target.isa.run 4 s) (X 17) h17 3 (d.extractLsb' 48 16)
  rw [← step_asm (asm_fetch (asm_drop ha 4) f4.1) pc4' (f4.2.2.trans herr), ← run_succ'] at r5
  have pc5 : read_pc (target.isa.run 5 s) = a + BitVec.ofNat 64 (4 * 5) := by rw [r5.2.1, pc4', pc4]
  have f5 := f4.trans r5.1
  have x17 : read_gpr 64 (X 17) (target.isa.run 5 s) = d := by
    rw [r5.2.2, if_pos rfl, r4.2.2, if_pos rfl, r3.2.2, if_pos rfl, r2.2.2, if_pos rfl]
    exact partInstall4 d
  have x16 : read_gpr 64 (X 16) (target.isa.run 5 s) = a := by
    rw [r5.2.2, if_neg (by decide), r4.2.2, if_neg (by decide), r3.2.2, if_neg (by decide),
      r2.2.2, if_neg (by decide), r1.2.2, if_pos rfl, hpc]
  -- 6: ADD X16, X16, X17
  have r6 := regWrite_regStep (target.isa.run 5 s) (X 16)
    (read_gpr 64 (X 16) (target.isa.run 5 s) + read_gpr 64 (X 17) (target.isa.run 5 s))
  rw [← exec_addReg (target.isa.run 5 s) (X 16) (X 16) (X 17) h16 h16 h17,
    ← step_asm (asm_fetch (asm_drop ha 5) f5.1) pc5 (f5.2.2.trans herr), ← run_succ'] at r6
  have pc6 : read_pc (target.isa.run 6 s) = a + BitVec.ofNat 64 (4 * 6) := by rw [r6.2.1, pc5, pc4]
  have f6 := f5.trans r6.1
  have x16' : read_gpr 64 (X 16) (target.isa.run 6 s) = t := by
    rw [r6.2.2, if_pos rfl, x16, x17, BitVec.add_comm, BitVec.sub_add_cancel]
  -- 7: BR X16
  have e7 : target.isa.run 7 s = write_pc t (target.isa.run 6 s) := by
    rw [run_succ', step_asm (asm_fetch (asm_drop ha 6) f6.1) pc6 (f6.2.2.trans herr), exec_brReg,
      x16']
  have f7 : Frame (target.isa.run 6 s) (target.isa.run 7 s) := by rw [e7]; exact Frame.write_pc _ _
  refine ⟨fun k hk => ?_, fun k hk => ?_, by rw [e7, read_pc_write_pc], fun q h16' h17' => ?_⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [run_zero, hpc]; simp
    · exact pc1
    · exact pc2
    · exact pc3
    · exact pc4'
    · exact pc5
    · exact pc6
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Frame.refl s
    · exact f1
    · exact f2
    · exact f3
    · exact f4
    · exact f5
    · exact f6
    · exact f6.trans f7
  · rw [e7, read_gpr_write_pc, r6.2.2, if_neg h16', r5.2.2, if_neg h17', r4.2.2, if_neg h17',
      r3.2.2, if_neg h17', r2.2.2, if_neg h17', r1.2.2, if_neg h16']

end Recomp.Arm64.Misc
