import RecompArm64.Templates.MiscRun
import RecompArm64.Templates.Alu
import RecompArm64.StubSpec
import Recomp.Core.Simulation

/-!
# The stubs at assembly level (group 2d): the exit stub, the panic stub, the entry stub

Kernel-only.
-/

namespace Recomp.Arm64.Misc

open Recomp.Arm64 RecompilerCore

/-! ## The context block is apart from the region, the page table and the djump table -/

theorem disj_ctx (L : Layout) (hd : LayoutDisjoint L) :
    (L.memBase.toNat + 2 ^ 32 ≤ L.ctxBase.toNat ∨ L.ctxBase.toNat + 160 ≤ L.memBase.toNat) ∧
    (L.permBase.toNat + numPages ≤ L.ctxBase.toNat ∨ L.ctxBase.toNat + 160 ≤ L.permBase.toNat) ∧
    (L.ctxBase.toNat + 160 ≤ L.djumpBase.toNat ∨
      L.djumpBase.toNat + 8 * L.djumpTable.length ≤ L.ctxBase.toNat) ∧
    L.ctxBase.toNat + 160 ≤ 2 ^ 64 ∧ L.memBase.toNat + 2 ^ 32 ≤ 2 ^ 64 ∧
    L.permBase.toNat + numPages ≤ 2 ^ 64 ∧ L.djumpBase.toNat + 8 * L.djumpTable.length ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, h3, h4, -, hp⟩ := hd
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
    List.not_mem_nil, false_or, List.Pairwise.nil, and_true, ctxBlockWords] at hp
  obtain ⟨⟨-, hmc, -, -⟩, ⟨hpc, -, -⟩, ⟨hcd, -⟩, -⟩ := hp
  simp only [ctxBlockWords] at h3
  -- `LayoutDisjoint` keeps the regions apart from all 22 context words; these are the 20 the
  -- module may write.
  exact ⟨by omega, by omega, by omega, by omega, h1, h2, h4⟩

theorem notInCtx_mem (L : Layout) (hd : LayoutDisjoint L) (a : Nat) (ha : a < 2 ^ 32) :
    ¬ InCtx L.ctxBase (L.memBase + BitVec.ofNat 64 a) := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := disj_ctx L hd
  simp only [InCtx, ctxWords, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := L.ctxBase.isLt; have := L.memBase.isLt
  omega

theorem notInCtx_perm (L : Layout) (hd : LayoutDisjoint L) (k : Nat) (hk : k < numPages) :
    ¬ InCtx L.ctxBase (L.permBase + BitVec.ofNat 64 k) := by
  obtain ⟨-, h2, -, h4, -, h6, -⟩ := disj_ctx L hd
  simp only [InCtx, ctxWords, numPages, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h2 h6 hk ⊢
  have := L.ctxBase.isLt; have := L.permBase.isLt
  omega

theorem notInCtx_djump (L : Layout) (hd : LayoutDisjoint L) (k : Nat) (hk : k < L.djumpTable.length)
    (j : Nat) (hj : j < 8) :
    ¬ InCtx L.ctxBase (L.djumpBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, h3, h4, -, -, h7⟩ := disj_ctx L hd
  simp only [InCtx, ctxWords, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := L.ctxBase.isLt; have := L.djumpBase.isLt
  omega

theorem notInCtx_of_writable (L : Layout) (a : BitVec 64) (h : ¬ L.Writable a) :
    ¬ InCtx L.ctxBase a := fun hc => h (Or.inr hc)

/-- What a run of the stubs keeps: code, error field, the base registers, and every byte outside
    the context block. -/
structure Keeps (s s' : ArmState) (cb : BitVec 64) : Prop where
  fetch : ∀ x, fetch_inst x s' = fetch_inst x s
  err : read_err s' = read_err s
  base : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 24 → read_gpr 64 r s' = read_gpr 64 r s
  mem : ∀ b, ¬ InCtx cb b → read_mem b s' = read_mem b s

theorem fixed_keeps {L : Layout} {s s' : ArmState} (hd : LayoutDisjoint L)
    (h : Keeps s s' L.ctxBase) (hf : Fixed target L s) : Fixed target L s' := by
  obtain ⟨hc, hdj, h1, h2, h3, h4, h5, hcfg⟩ := hf
  refine ⟨⟨hc.1, fun k hk => (h.fetch _).trans (hc.2 k hk)⟩, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hdj k hk]
    exact readWord_congr fun j hj => h.mem _ (notInCtx_djump L hd k hk j hj)
  · exact (h.base memBaseReg (by decide) (by decide)).trans h1
  · exact (h.base permBaseReg (by decide) (by decide)).trans h2
  · exact (h.base djumpBaseReg (by decide) (by decide)).trans h3
  · exact (h.base ctxBaseReg (by decide) (by decide)).trans h4
  · exact (h.base exitReg (by decide) (by decide)).trans h5
  · show read_err s' = _; exact h.err.trans hcfg

theorem memRel_keeps {L : Layout} {s s' : ArmState} {μ : PVM.Memory} (hd : LayoutDisjoint L)
    (h : Keeps s s' L.ctxBase) (hm : MemRel target L s μ) : MemRel target L s' μ :=
  ⟨fun a ha => (h.mem _ (notInCtx_mem L hd a ha)).trans (hm.1 a ha),
    fun k hk => (h.mem _ (notInCtx_perm L hd k hk)).trans (hm.2 k hk)⟩

/-! ## Segments of the stubs' runs -/

theorem seg_of_store_run {L : Layout} {s : ArmState} {a : BitVec 64} {n : Nat}
    (hpc : ∀ k, k < n → read_pc (target.isa.run k s) = a + BitVec.ofNat 64 (4 * k))
    (hmem : ∀ k, k ≤ n → ∀ b, ¬ InCtx L.ctxBase b → read_mem b (target.isa.run k s) = read_mem b s)
    (hx : ∀ k, k < n → a + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) : Segment target L s n :=
  ⟨fun k hk => by rw [show target.isa.pc = read_pc from rfl, hpc k hk]; exact hx k hk,
    fun k hk b hb => hmem k hk b (notInCtx_of_writable L b hb)⟩

theorem seg_one {L : Layout} {s : ArmState} (hpc : read_pc s ≠ L.exitAddr)
    (hmem : ∀ b, ¬ InCtx L.ctxBase b → read_mem b (stepi s) = read_mem b s) :
    Segment target L s 1 :=
  ⟨fun k hk => by obtain rfl : k = 0 := by omega
                  exact hpc,
    fun k hk b hb => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · rfl
      · exact hmem b (notInCtx_of_writable L b hb)⟩

/-! ## Instructions -/

/-- `ORR Xd, XZR, Xm, LSR #sh`. -/
def lsrImm (d m : BitVec 5) (sh : BitVec 6) : ArmInst :=
  .DPR (.Logical_shifted_reg
    { sf := 1#1, opc := 1#2, shift := 1#2, N := 0#1, Rm := m, imm6 := sh, Rn := 31#5, Rd := d })

theorem exec_lsrImm (s : ArmState) (d m : BitVec 5) (sh : BitVec 6) (hd : d ≠ 31#5)
    (hm : m ≠ 31#5) :
    exec_inst (lsrImm d m sh) s = regStep s d (read_gpr 64 m s >>> sh.toNat) := by
  simp only [lsrImm, exec_inst, DPR.exec_logical_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hm, decode_shift, shift_reg, DPR.decode_op,
    DPR.exec_logical_shifted_reg_op, regStep]

/-- `BR Xn`. -/
def brReg (n : BitVec 5) : ArmInst :=
  .BR (.Uncond_branch_reg { opc := 0b0000#4, op2 := 0b11111#5, op3 := 0#6, Rn := n, op4 := 0#5 })

theorem exec_brReg (s : ArmState) (n : BitVec 5) :
    exec_inst (brReg n) s = write_pc (read_gpr 64 n s) s := by
  simp only [brReg, exec_inst, BR.exec_uncond_branch_reg]
  simp

/-! ## Code views -/

theorem asm_drop {s : ArmState} {a : BitVec 64} {xs : List ArmInst} (h : AsmAt s a xs) (k : Nat) :
    AsmAt s (a + BitVec.ofNat 64 (4 * k)) (xs.drop k) := by
  intro j hj
  simp only [List.length_drop] at hj
  obtain ⟨w, hw, hd⟩ := h (k + j) (by omega)
  refine ⟨w, ?_, by simpa using hd⟩
  rw [← hw]; congr 1
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem asm_fetch {s s' : ArmState} {a : BitVec 64} {xs : List ArmInst} (h : AsmAt s a xs)
    (hf : ∀ x, fetch_inst x s' = fetch_inst x s) : AsmAt s' a xs := by
  intro k hk; obtain ⟨w, hw, hd⟩ := h k hk; exact ⟨w, (hf _).trans hw, hd⟩

/-! ## The exit stub -/

def exitSt1 : List (BitVec 5 × Nat) := [(X 13, 0), (X 14, 1), (X 15, 2), (X 19, 3)]
def exitSt2 : List (BitVec 5 × Nat) :=
  [(X 14, 4), (X 0, 5), (X 1, 6), (X 2, 7), (X 3, 8), (X 4, 9), (X 5, 10), (X 6, 11), (X 7, 12),
   (X 8, 13), (X 9, 14), (X 10, 15), (X 11, 16), (X 12, 17)]

def strP (p : BitVec 5 × Nat) : ArmInst := strCtx p.1 p.2

/-- The exit stub: store kind, payload, ı, ϱ; ϱ̃ = kind >> 2; store ϱ̃ and φ; `BR X24`. -/
def exitAsm : List ArmInst :=
  exitSt1.map strP ++ [lsrImm (X 14) (X 13) 2#6] ++ exitSt2.map strP ++ [brReg (X 24)]

theorem exitAsm_length : exitAsm.length = 20 := rfl

/-- ϱ̃ from the status kind: 1 exactly for F and ħ. -/
theorem kind_shift (st : PVM.Status) :
    (statusWords st).1 >>> 2 = (if exitCharged st then 1 else 0) := by
  cases st <;> simp [statusWords, exitCharged] <;> decide

theorem keeps_store_run {s s' : ArmState} {cb : BitVec 64}
    (hf : ∀ x, fetch_inst x s' = fetch_inst x s) (he : read_err s' = read_err s)
    (hg : ∀ r, read_gpr 64 r s' = read_gpr 64 r s)
    (hm : ∀ b, ¬ InCtx cb b → read_mem b s' = read_mem b s) : Keeps s s' cb :=
  ⟨hf, he, fun r _ _ => hg r, hm⟩

theorem Keeps.trans {s₁ s₂ s₃ : ArmState} {cb : BitVec 64} (h₁ : Keeps s₁ s₂ cb)
    (h₂ : Keeps s₂ s₃ cb) : Keeps s₁ s₃ cb :=
  ⟨fun x => (h₂.fetch x).trans (h₁.fetch x), h₂.err.trans h₁.err,
    fun r a b => (h₂.base r a b).trans (h₁.base r a b), fun b hb => (h₂.mem b hb).trans (h₁.mem b hb)⟩

theorem Keeps.of_frame {s s' : ArmState} {cb : BitVec 64} (h : Frame s s')
    (hb : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 24 → read_gpr 64 r s' = read_gpr 64 r s) :
    Keeps s s' cb :=
  ⟨h.1, h.2.2, hb, fun b _ => h.2.1 b⟩

/-- **The exit stub at assembly level.** From `e`, with `exitAsm` installed there and none of the
    stub's 20 addresses being the return address, the exit stub meets the contract `ExitOK`
    (X24 holds the return address by `Fixed`). -/
theorem exit_ok (L : Layout) (e : BitVec 64) (hd : LayoutDisjoint L)
    (hx : ∀ k, k < 20 → e + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (s : ArmState) (r : PVM.Result) (hpc : read_pc s = e) (hasm : AsmAt s e exitAsm)
    (hF : Fixed target L s) (hR : RegsRel target s r.regs) (hM : MemRel target L s r.mem)
    (hg : read_gpr 64 gasReg s = r.gas.toBitVec)
    (h13 : read_gpr 64 (X 13) s = (statusWords r.status).1)
    (h14 : read_gpr 64 (X 14) s = (statusWords r.status).2)
    (h15 : read_gpr 64 (X 15) s = BitVec.ofNat 64 r.pc)
    (hch : r.charged = exitCharged r.status) :
    ∃ m, 0 < m ∧ Segment target L s m ∧ AtExit target L (target.isa.run m s) r := by
  have hF0 := hF
  obtain ⟨-, -, -, -, -, h23, h24, herr⟩ := hF
  replace herr : read_err s = StateError.None := herr
  replace h23 : read_gpr 64 (X 23) s = L.ctxBase := h23
  replace h24 : read_gpr 64 (X 24) s = L.exitAddr := h24
  have hcb := (disj_ctx L hd).2.2.2.1
  set cb := L.ctxBase
  -- phase 1: four stores
  have asm1 : AsmAt s e (exitSt1.map strP) := hasm.append_left.append_left.append_left
  obtain ⟨p1, e1, f1, g1, w1, o1, c1, m1⟩ :=
    store_run cb hcb exitSt1 s e asm1 hpc herr h23
      (by intro p hp; simp [exitSt1] at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by decide)
  have hl1 : exitSt1.length = 4 := rfl
  rw [hl1] at p1 e1 f1 g1 w1 o1 c1 m1
  set s1 := target.isa.run 4 s with hs1
  -- phase 2: ϱ̃ := X13 >>> 2
  have asm2 : AsmAt s1 (e + BitVec.ofNat 64 (4 * 4)) (exitAsm.drop 4) :=
    asm_fetch (asm_drop hasm 4) f1
  have hpc1 : read_pc s1 = e + BitVec.ofNat 64 (4 * 4) := by simpa [exitSt1] using p1
  obtain ⟨wd2, hf2, hd2⟩ := (show AsmAt s1 _ (lsrImm (X 14) (X 13) 2#6 :: _) from asm2).head
  have e2 : stepi s1 = regStep s1 (X 14) (read_gpr 64 (X 13) s1 >>> 2) := by
    rw [stepi_of_decode e1 (hpc1 ▸ hf2) hd2, exec_lsrImm _ _ _ _ (by decide) (by decide)]
    rfl
  set s2 := stepi s1 with hs2
  have rw2 := regWrite_regStep s1 (X 14) (read_gpr 64 (X 13) s1 >>> 2)
  rw [← e2] at rw2
  obtain ⟨fr2, pc2, g2⟩ := rw2
  -- phase 3: fourteen stores
  have asm3 : AsmAt s2 (e + BitVec.ofNat 64 (4 * 5)) (exitSt2.map strP) :=
    (asm_fetch (asm_drop hasm 5) (fun x => (fr2.1 x).trans (f1 x))).append_left
  have hpc2 : read_pc s2 = e + BitVec.ofNat 64 (4 * 5) := by
    rw [pc2, hpc1]; exact pc4 e 4
  obtain ⟨p3, e3, f3, g3, w3, o3, c3, m3⟩ :=
    store_run cb hcb exitSt2 s2 _ asm3 hpc2 (fr2.2.2.trans e1)
      (by rw [g2, if_neg (by decide), g1]; exact h23)
      (by intro p hp; simp [exitSt2] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide)
      (by decide)
  have hl3 : exitSt2.length = 14 := rfl
  rw [hl3] at p3 e3 f3 g3 w3 o3 c3 m3
  set s3 := target.isa.run 14 s2 with hs3
  -- phase 4: BR X24
  have asm4 : AsmAt s3 (e + BitVec.ofNat 64 (4 * 19)) [brReg (X 24)] :=
    asm_fetch (asm_drop hasm 19) (fun x => (f3 x).trans ((fr2.1 x).trans (f1 x)))
  have hpc3 : read_pc s3 = e + BitVec.ofNat 64 (4 * 19) := by
    rw [p3, BitVec.add_assoc]; congr 1
  obtain ⟨wd4, hf4, hd4⟩ := asm4.head
  have err3 : read_err s3 = StateError.None := e3
  have e4 : stepi s3 = write_pc (read_gpr 64 (X 24) s3) s3 := by
    rw [stepi_of_decode err3 (hpc3 ▸ hf4) hd4, exec_brReg]
  set s4 := stepi s3 with hs4
  -- register values through the phases
  have gs2 : ∀ q : BitVec 5, q ≠ X 14 → read_gpr 64 q s2 = read_gpr 64 q s := fun q hq => by
    rw [g2, if_neg hq, g1]
  have gs3 : ∀ q, read_gpr 64 q s3 = read_gpr 64 q s2 := g3
  have x24 : read_gpr 64 (X 24) s3 = L.exitAddr := by
    rw [gs3, gs2 _ (by decide), h24]
  -- the whole run
  have hrun : target.isa.run 20 s = s4 := by
    rw [show 20 = 4 + (1 + (14 + 1)) from rfl, run_add, run_add, run_add, run_one, run_one]
  -- what the run keeps
  have K1 : Keeps s s1 cb := keeps_store_run f1 (e1.trans herr.symm) g1 (m1 4 (Nat.le_refl 4))
  have K2 : Keeps s1 s2 cb := Keeps.of_frame fr2 fun q h1 h2 => by
    rw [g2, if_neg]; intro hq; subst hq; simp [X] at h1
  have K3 : Keeps s2 s3 cb := keeps_store_run f3 (e3.trans (fr2.2.2.trans e1).symm) g3 (m3 14 (Nat.le_refl 14))
  have fr4 : Frame s3 s4 := by rw [e4]; exact Frame.write_pc _ _
  have K4 : Keeps s3 s4 cb := Keeps.of_frame fr4 fun q _ _ => by rw [e4, read_gpr_write_pc]
  have K : Keeps s s4 cb := ((K1.trans K2).trans K3).trans K4
  -- the words of the context block
  have rw43 : ∀ v, target.isa.readWord s4 v = target.isa.readWord s3 v := readWord_frame fr4
  have rw21 : ∀ v, target.isa.readWord s2 v = target.isa.readWord s1 v := readWord_frame fr2
  have early : ∀ t w, (t, w) ∈ exitSt1 → target.isa.readWord s4 (cw cb w) = read_gpr 64 t s := by
    intro t w hm
    have hw : w < 4 := by simp [exitSt1] at hm; omega
    rw [rw43, o3 w (by omega) (by simp [exitSt2]; omega), rw21, w1 (t, w) hm]
  have late : ∀ t w, (t, w) ∈ exitSt2 → target.isa.readWord s4 (cw cb w) = read_gpr 64 t s2 := by
    intro t w hm; rw [rw43, w3 (t, w) hm]
  refine ⟨20, by decide, ?_, ?_⟩
  · -- the segment
    have S1 : Segment target L s 4 := seg_of_store_run c1 m1 (fun k hk => hx k (by omega))
    have S2 : Segment target L (target.isa.run 4 s) 1 :=
      seg_one (by rw [← hs1, hpc1]; exact hx 4 (by decide)) (fun b hb => fr2.2.1 b)
    have S3 : Segment target L (target.isa.run (4 + 1) s) 14 := by
      rw [run_add, run_one, ← hs1]
      refine seg_of_store_run c3 m3 (fun k hk => ?_)
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 5) + BitVec.ofNat 64 (4 * k) =
        BitVec.ofNat 64 (4 * (5 + k)) by apply BitVec.eq_of_toNat_eq; simp; omega]
      exact hx (5 + k) (by omega)
    have S4 : Segment target L (target.isa.run (4 + 1 + 14) s) 1 := by
      rw [run_add, run_add, run_one, ← hs1]
      exact seg_one (by rw [hpc3]; exact hx 19 (by decide)) (fun b hb => fr4.2.1 b)
    exact Segment.trans (Segment.trans (Segment.trans S1 S2) S3) S4
  rw [hrun]
  refine ⟨fixed_keeps hd K hF0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, memRel_keeps hd K hM⟩
  · show read_pc s4 = _; rw [e4, read_pc_write_pc, x24]
  · show target.isa.readWord s4 (cw cb 0) = _; rw [early (X 13) 0 (by simp [exitSt1]), h13]
  · show target.isa.readWord s4 (cw cb 1) = _; rw [early (X 14) 1 (by simp [exitSt1]), h14]
  · show target.isa.readWord s4 (cw cb 2) = _; rw [early (X 15) 2 (by simp [exitSt1]), h15]
  · show target.isa.readWord s4 (cw cb 3) = _; rw [early (X 19) 3 (by simp [exitSt1])]; exact hg
  · show target.isa.readWord s4 (cw cb 4) = _
    rw [late (X 14) 4 (by simp [exitSt2]), g2, if_pos rfl, g1, h13, kind_shift, hch]
  · intro k
    show target.isa.readWord s4 (cw cb (5 + k.val)) = _
    have hk := hR k
    simp only [show target.regMap = regMap from rfl] at hk
    rw [late (regMap k) (5 + k.val) (by fin_cases k <;> simp [exitSt2, regMap]),
      gs2 _ (by fin_cases k <;> decide), hk]

/-! ## The panic stub -/

/-- The panic stub: X13 := 2 (☇), X14 := 0, X15 := 0; it falls into the exit stub. -/
def panicAsm : List ArmInst := [movz (X 13) 0 2#16, movz (X 14) 0 0#16, movz (X 15) 0 0#16]

theorem step_movz0 {s : ArmState} {a : BitVec 64} {r : BitVec 5} {k : BitVec 16}
    {xs : List ArmInst} (hasm : AsmAt s a (movz r 0 k :: xs)) (hpc : read_pc s = a)
    (herr : read_err s = StateError.None) (hr : r ≠ 31#5) :
    RegWrite s (stepi s) r (k.setWidth 64) := by
  obtain ⟨w, hf, hdec⟩ := hasm.head
  rw [stepi_of_decode herr (hpc ▸ hf) hdec]
  exact exec_movz0 s r hr k

theorem regWrite_keeps {s s' : ArmState} {r : BitVec 5} {v : BitVec 64} {cb : BitVec 64}
    (h : RegWrite s s' r v) (hr : r.toNat < 20) : Keeps s s' cb :=
  Keeps.of_frame h.1 fun q h1 _ => by
    rw [h.2.2 q, if_neg]; intro e; subst e; omega

/-- **The panic stub at assembly level.** -/
theorem panic_ok (L : Layout) (p : BitVec 64) (hd : LayoutDisjoint L)
    (hx : ∀ k, k < 23 → p + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) (hpc : read_pc s = p)
    (hasm : AsmAt s p (panicAsm ++ exitAsm)) (hF : Fixed target L s) (hR : RegsRel target s φ) (hM : MemRel target L s μ)
    (hg : read_gpr 64 gasReg s = gas.toBitVec) :
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s) ⟨.panic, 0, gas, false, φ, μ⟩ := by
  have herr : read_err s = StateError.None := hF.2.2.2.2.2.2.2
  -- three register writes
  have r1 := step_movz0 (r := X 13) (k := 2#16) hasm hpc herr (by decide)
  set s1 := stepi s with hs1
  have hpc1 : read_pc s1 = p + 4#64 := by rw [r1.2.1, hpc]
  have r2 := step_movz0 (r := X 14) (k := 0#16) (asm_fetch hasm.tail r1.1.1) hpc1
    (r1.1.2.2.trans herr) (by decide)
  set s2 := stepi s1 with hs2
  have hpc2 : read_pc s2 = p + 4#64 + 4#64 := by rw [r2.2.1, hpc1]
  have r3 := step_movz0 (r := X 15) (k := 0#16)
    (asm_fetch hasm.tail.tail (fun x => (r2.1.1 x).trans (r1.1.1 x))) hpc2
    (r2.1.2.2.trans (r1.1.2.2.trans herr)) (by decide)
  set s3 := stepi s2 with hs3
  have K : Keeps s s3 L.ctxBase :=
    ((regWrite_keeps r1 (by decide)).trans (regWrite_keeps r2 (by decide))).trans
      (regWrite_keeps r3 (by decide))
  have g3 : ∀ q : BitVec 5, q.toNat < 13 ∨ 15 < q.toNat → read_gpr 64 q s3 = read_gpr 64 q s := by
    intro q hq
    rw [r3.2.2 q, if_neg, r2.2.2 q, if_neg, r1.2.2 q, if_neg] <;>
      (intro e; subst e; simp [X] at hq)
  have e3 : p + 4#64 + 4#64 + 4#64 = p + BitVec.ofNat 64 (4 * 3) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hpc3 : read_pc s3 = p + BitVec.ofNat 64 (4 * 3) := by rw [r3.2.1, hpc2, e3]
  have hrun : target.isa.run 3 s = s3 := rfl
  -- then the exit stub
  obtain ⟨m, hm, hseg, hat⟩ := exit_ok L (p + BitVec.ofNat 64 (4 * 3)) hd
    (fun k hk => by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (4 * 3) + BitVec.ofNat 64 (4 * k) =
        BitVec.ofNat 64 (4 * (3 + k)) by apply BitVec.eq_of_toNat_eq; simp; omega]
      exact hx (3 + k) (by omega))
    s3 ⟨.panic, 0, gas, false, φ, μ⟩ hpc3
    (asm_fetch (by have h := asm_drop hasm 3; rwa [show (panicAsm ++ exitAsm).drop 3 = exitAsm from rfl] at h) K.fetch)
    (fixed_keeps hd K hF)
    (fun k => by
      show read_gpr 64 (regMap k) s3 = _
      rw [g3 _ (Or.inl (regMap_lt k))]; exact hR k)
    (memRel_keeps hd K hM)
    ((g3 gasReg (by decide)).trans hg)
    (by rw [r3.2.2, if_neg (by decide), r2.2.2, if_neg (by decide), r1.2.2, if_pos rfl]; rfl)
    (by rw [r3.2.2, if_neg (by decide), r2.2.2, if_pos rfl]; rfl)
    (by rw [r3.2.2, if_pos rfl]; rfl)
    rfl
  refine ⟨3 + m, by omega, ?_, by rw [run_add, hrun]; exact hat⟩
  refine Segment.trans ⟨fun k hk => ?_, fun k hk b hb => ?_⟩ (by rw [hrun]; exact hseg)
  · show read_pc (target.isa.run k s) ≠ _
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [run_zero, hpc]; simpa using hx 0 (by decide)
    · rw [run_one, hpc1]; simpa using hx 1 (by decide)
    · rw [show target.isa.run 2 s = s2 from rfl, hpc2]
      rw [BitVec.add_assoc]; simpa using hx 2 (by decide)
  · have nb := notInCtx_of_writable L b hb
    show read_mem b (target.isa.run k s) = read_mem b s
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rfl
    · exact (regWrite_keeps (cb := L.ctxBase) r1 (by decide)).mem b nb
    · exact ((regWrite_keeps r1 (by decide)).trans (regWrite_keeps r2 (by decide))).mem b nb
    · exact K.mem b nb

/-! ## The entry stub -/

def callLd : List (BitVec 5 × Nat) :=
  [(X 19, 3), (X 0, 5), (X 1, 6), (X 2, 7), (X 3, 8), (X 4, 9), (X 5, 10), (X 6, 11), (X 7, 12),
   (X 8, 13), (X 9, 14), (X 10, 15), (X 11, 16), (X 12, 17), (X 16, 18)]

def ldrP (p : BitVec 5 × Nat) : ArmInst := ldrCtx p.1 p.2

/-- The entry stub: ϱ and φ from the context block, then `BR` to the entry in word 18. -/
def callAsm : List ArmInst := callLd.map ldrP ++ [brReg (X 16)]

/-- **The entry stub at assembly level.** From `Called` (which puts the requested native entry
    in context word 18), it reaches `AtPvm` for (ı, ϱ, ϱ̃, φ, μ). -/
theorem call_ok (L : Layout) (c : BitVec 64)
    (hx : ∀ k, k < 16 → c + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (s : ArmState) (i gas : UInt64) (ch : Bool) (φ : PVM.Regs) (μ : PVM.Memory)
    (hpc : read_pc s = c) (hasm : AsmAt s c callAsm)
    (hC : Called target L s i gas ch φ μ) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ AtPvm target L (target.isa.run n s) i.toNat gas ch φ μ := by
  obtain ⟨hF, -, -, h3, -, hφ, h18, hM⟩ := hC
  have hF0 := hF
  obtain ⟨-, -, -, -, -, h23, -, herr⟩ := hF
  replace herr : read_err s = StateError.None := herr
  replace h23 : read_gpr 64 (X 23) s = L.ctxBase := h23
  obtain ⟨p1, fr1, w1, o1, c1, m1⟩ :=
    load_run L.ctxBase callLd s c hasm.append_left hpc herr h23
      (by intro p hp; simp [callLd] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> decide)
      (by decide)
  have hl : callLd.length = 15 := rfl
  rw [hl] at p1 fr1 w1 o1 c1 m1
  set s1 := target.isa.run 15 s with hs1
  have asm2 : AsmAt s1 (c + BitVec.ofNat 64 (4 * 15)) [brReg (X 16)] :=
    asm_fetch (asm_drop hasm 15) fr1.1
  obtain ⟨wd, hf, hdec⟩ := asm2.head
  have e2 : stepi s1 = write_pc (read_gpr 64 (X 16) s1) s1 := by
    rw [stepi_of_decode (fr1.2.2.trans herr) (p1 ▸ hf) hdec, exec_brReg]
  set s2 := stepi s1 with hs2
  have fr2 : Frame s1 s2 := by rw [e2]; exact Frame.write_pc _ _
  have g2 : ∀ q, read_gpr 64 q s2 = read_gpr 64 q s1 := fun q => by rw [e2, read_gpr_write_pc]
  have hrun : target.isa.run 16 s = s2 := by rw [show 16 = 15 + 1 from rfl, run_add, run_one]
  have base : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 24 → read_gpr 64 r s2 = read_gpr 64 r s :=
    fun r h1 h2 => by
      rw [g2, o1 r (fun hm => by
        simp only [callLd, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> (subst h; simp [X] at h1 h2))]
  refine ⟨16, by decide, ?_, ?_⟩
  · show Segment target L s (15 + 1)
    refine Segment.trans (seg_of_store_run c1 (fun k hk b _ => (m1 k hk).2.1 b)
      (fun k hk => hx k (by omega))) ?_
    exact seg_one (by rw [← hs1, p1]; exact hx 15 (by decide)) (fun b _ => fr2.2.1 b)
  rw [hrun]
  have ld : ∀ t w, (t, w) ∈ callLd → read_gpr 64 t s2 = target.isa.readWord s (L.ctxWord w) := by
    intro t w hm; rw [g2, w1 (t, w) hm]; rfl
  refine ⟨fixed_frame (fr1.trans fr2) (fun r h1 h2 => base r h1 (by omega)) hF0, ?_, ?_, ?_,
    memRel_frame (fr1.trans fr2) hM⟩
  · show read_pc s2 = _
    rw [e2, read_pc_write_pc, ← g2, ld (X 16) 18 (by simp [callLd]), h18]
  · show read_gpr 64 (X 19) s2 = _
    rw [ld (X 19) 3 (by simp [callLd]), h3]
  · intro k
    show read_gpr 64 (regMap k) s2 = _
    rw [ld (regMap k) (5 + k.val) (by fin_cases k <;> simp [callLd, regMap])]
    exact hφ k

end Recomp.Arm64.Misc
