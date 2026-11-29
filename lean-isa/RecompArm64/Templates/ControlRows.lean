import RecompArm64.Templates.ControlRun

/-!
# The control templates, row by row (group 2c)

Each row lemma proves `ControlTemplateOK`'s conclusion for one row. `Hyps` bundles the
obligation's hypotheses; `Hyps.setup` extracts what every row uses. Kernel-only.
-/

namespace Recomp.Arm64.Control

open RecompilerCore

/-- The hypotheses of `ControlTemplateOK` for one context and start state. -/
structure Hyps (B : Backend) (exitStub : Layout → BitVec 64) (L : Layout) (P : PVM.Program)
    (i : Nat) (c : Ctx) (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) : Prop where
  ctrl : Spec.Recomp.isCtrl c.ins = true
  ctx : CtxFor L (B.panicStub L) P i c
  exit : ∀ k, k < (emitControl B.panicStub exitStub c).length →
    L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr
  inCode : (L.entryL i - L.codeBase).toNat + 4 * (emitControl B.panicStub exitStub c).length ≤
    L.code.length
  cont : c.term = false →
    c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitControl B.panicStub exitStub c).length)
  cc : ControlCtxOK L (B.panicStub L) (exitStub L) P i c
  panic : PanicOK L (B.panicStub L)
  exitOK : ExitOK L (exitStub L)
  asm : AsmAt s (L.entryL i) (emitControl B.panicStub exitStub c)
  atPvm : AtPvm target L s i gas true φ μ

variable {B : Backend} {exitStub : Layout → BitVec 64} {L : Layout} {P : PVM.Program} {i : Nat}
  {c : Ctx} {s : ArmState} {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}

namespace Hyps

theorem pc (h : Hyps B exitStub L P i c s gas φ μ) : read_pc s = L.entryL i := h.atPvm.2.1

theorem err (h : Hyps B exitStub L P i c s gas φ μ) : read_err s = StateError.None :=
  h.atPvm.1.2.2.2.2.2.2

theorem inv (h : Hyps B exitStub L P i c s gas φ μ) : Inv L s gas φ μ :=
  ⟨h.atPvm.1, h.atPvm.2.2.1, h.atPvm.2.2.2.1, h.atPvm.2.2.2.2⟩

theorem decode (h : Hyps B exitStub L P i c s gas φ μ) : P.decode i = some c.ins := by
  exact h.ctx.2.2.1

theorem layout (h : Hyps B exitStub L P i c s gas φ μ) : c.layout = L := h.ctx.2.1

theorem ci (h : Hyps B exitStub L P i c s gas φ μ) : c.i = i := h.ctx.1

theorem term (h : Hyps B exitStub L P i c s gas φ μ) :
    PVM.isTerminator (P.zeta i) = Spec.Recomp.ctrlTerm c.ins :=
  Spec.Recomp.isTerminator_of_ctrl P i h.decode h.ctrl

theorem free (h : Hyps B exitStub L P i c s gas φ μ) :
    P.freeStep i φ μ = ((P.exec i c.ins φ μ).status, (P.exec i c.ins φ μ).pc,
      (P.exec i c.ins φ μ).regs, (P.exec i c.ins φ μ).mem) :=
  Spec.Recomp.freeStep_nonmem P i φ μ h.decode (Spec.Recomp.isMemRow_ctrl h.ctrl)

/-- The static target, as `CtxFor` and `ControlCtxOK` resolve it. -/
theorem target (h : Hyps B exitStub L P i c s gas φ μ) {r : PVM.Status × Nat}
    (hr : resolveC P i c.ins = some r) :
    InCode L c.target ∧ (r.1 = .cont → c.target ≠ B.panicStub L) ∧
      c.target = if r.1 = .cont then L.entryC r.2 else B.panicStub L :=
  h.cc.2.2.2.2.1 r hr

theorem near_ok (h : Hyps B exitStub L P i c s gas φ μ) {t : BitVec 64} {k : Nat}
    (hk : k < (emitControl B.panicStub exitStub c).length) (ht : InCode L t)
    (hn : decide (L.code.length ≤ 2 ^ 20) = true) :
    NearOK L.codeBase (L.entryL i + BitVec.ofNat 64 (4 * k)) t :=
  nearOK_of (of_decide_eq_true hn) h.inCode hk h.cc.1.2 ht

theorem near_ok0 (h : Hyps B exitStub L P i c s gas φ μ) {t : BitVec 64}
    (hl : 0 < (emitControl B.panicStub exitStub c).length) (ht : InCode L t)
    (hn : decide (L.code.length ≤ 2 ^ 20) = true) : NearOK L.codeBase (L.entryL i) t := by
  have := h.near_ok hl ht hn
  simpa using this

end Hyps

/-- From a `Reach` to the static target of a terminator that leaves φ, μ unchanged, to
    `InstrPost`: ▸ at `entryC b`, or ☇ through the panic stub. -/
theorem post_of_reach_static (h : Hyps B exitStub L P i c s gas φ μ) {n : Nat}
    {φ' : PVM.Regs} {r : PVM.Status × Nat}
    (hr : resolveC P i c.ins = some r) (hst : r.1 = .cont ∨ r.1 = .panic)
    (hfree : P.freeStep i φ μ = (r.1, r.2, φ', μ)) (hterm : PVM.isTerminator (P.zeta i) = true)
    (hR : 0 < n ∧ Segment target L s n ∧ read_pc (target.isa.run n s) = c.target ∧
      Inv L (target.isa.run n s) gas φ' μ) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  obtain ⟨hn, hseg, hp, hi⟩ := hR
  obtain ⟨-, -, ht⟩ := h.target hr
  rcases hst with hc | hc
  · refine ⟨n, hn, hseg, ?_⟩
    simp only [InstrPost, hfree, hc, hterm, Bool.not_true]
    exact atPvm_of hi (by rw [hp, ht, if_pos hc]; rfl)
  · rw [ht, if_neg (by rw [hc]; decide)] at hp
    obtain ⟨n', hn', hseg', hat⟩ := panic_of h.panic hn hseg hp hi
    refine ⟨n', hn', hseg', ?_⟩
    simp only [InstrPost, hfree, hc]
    exact hat

/-! ## `jump` -/

theorem jump_ok (h : Hyps B exitStub L P i c s gas φ μ) (x : Int)
    (hins : c.ins = .oneOffset .jump x) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitControl B.panicStub exitStub c =
      jumpTo (decide (L.code.length ≤ 2 ^ 20)) (L.entryL i) c.target := by
    simp only [emitControl, hins, h.layout, h.ci]
  have hasm : AsmAt s (L.entryL i)
      (jumpTo (decide (L.code.length ≤ 2 ^ 20)) (L.entryL i) c.target ++ []) := by
    rw [List.append_nil, ← hemit]; exact h.asm
  have hr : resolveC P i c.ins = some (P.sjump i x) := by rw [hins]; rfl
  obtain ⟨hin, -, -⟩ := h.target hr
  have hR := reach_jump hasm h.pc h.err
    (fun hn => h.near_ok0 (by rw [hemit]; exact jumpTo_length_pos _ _ _) hin hn)
    (fun k hk => h.exit k (by rw [hemit]; exact hk))
  obtain ⟨hn, hseg, hp, hF, hg⟩ := hR
  have hterm : PVM.isTerminator (P.zeta i) = true := by rw [h.term, hins]; rfl
  refine post_of_reach_static h hr (Spec.Pvm.sjump_status P i x) ?_ hterm
    ⟨hn, hseg, hp, inv_frame h.inv hF (fun r hk => hg r ?_ ?_)⟩
  · rw [h.free, hins, Spec.Pvm.exec_jump]
  · rintro rfl; rcases hk with hk | hk <;> simp_all
  · rintro rfl; rcases hk with hk | hk <;> simp_all

theorem keep16 {r : BitVec 5} (hk : Kept r) : r ≠ X 16 := by
  rintro rfl; rcases hk with hk | hk <;> simp_all

theorem keep17 {r : BitVec 5} (hk : Kept r) : r ≠ X 17 := by
  rintro rfl; rcases hk with hk | hk <;> simp_all

/-! ## `fallthrough` -/

theorem fallthrough_ok (h : Hyps B exitStub L P i c s gas φ μ)
    (hins : c.ins = .noArgs .fallthrough) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitControl B.panicStub exitStub c =
      jumpTo (decide (L.code.length ≤ 2 ^ 20)) (L.entryL i) c.target := by
    simp only [emitControl, hins, h.layout, h.ci]
  have hasm : AsmAt s (L.entryL i)
      (jumpTo (decide (L.code.length ≤ 2 ^ 20)) (L.entryL i) c.target ++ []) := by
    rw [List.append_nil, ← hemit]; exact h.asm
  have hr : resolveC P i c.ins = some (P.sjump i (P.next i)) := by rw [hins]; rfl
  obtain ⟨hin, -, -⟩ := h.target hr
  obtain ⟨hn, hseg, hp, hF, hg⟩ := reach_jump hasm h.pc h.err
    (fun hn => h.near_ok0 (by rw [hemit]; exact jumpTo_length_pos _ _ _) hin hn)
    (fun k hk => h.exit k (by rw [hemit]; exact hk))
  have hterm : PVM.isTerminator (P.zeta i) = true := by rw [h.term, hins]; rfl
  refine post_of_reach_static h hr (Spec.Pvm.sjump_status P i _) ?_ hterm
    ⟨hn, hseg, hp, inv_frame h.inv hF (fun r hk => hg r (keep16 hk) (keep17 hk))⟩
  rw [h.free, hins, Spec.Pvm.exec_fallthrough]

/-! ## `trap` -/

theorem trap_ok (h : Hyps B exitStub L P i c s gas φ μ) (hins : c.ins = .noArgs .trap) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitControl B.panicStub exitStub c =
      jumpTo (decide (L.code.length ≤ 2 ^ 20)) (L.entryL i) (B.panicStub L) := by
    simp only [emitControl, hins, h.layout, h.ci]
  have hasm : AsmAt s (L.entryL i)
      (jumpTo (decide (L.code.length ≤ 2 ^ 20)) (L.entryL i) (B.panicStub L) ++ []) := by
    rw [List.append_nil, ← hemit]; exact h.asm
  obtain ⟨hn, hseg, hp, hF, hg⟩ := reach_jump hasm h.pc h.err
    (fun hn => h.near_ok0 (by rw [hemit]; exact jumpTo_length_pos _ _ _) h.cc.2.1 hn)
    (fun k hk => h.exit k (by rw [hemit]; exact hk))
  obtain ⟨n', hn', hseg', hat⟩ := panic_of h.panic hn hseg hp
    (inv_frame h.inv hF (fun r hk => hg r (keep16 hk) (keep17 hk)))
  refine ⟨n', hn', hseg', ?_⟩
  simp only [InstrPost, h.free, hins, Spec.Pvm.exec_trap]
  exact hat

/-! ## `unlikely` -/

theorem unlikely_ok (h : Hyps B exitStub L P i c s gas φ μ) (hins : c.ins = .noArgs .unlikely) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitControl B.panicStub exitStub c = [movz (X 13) 0 0#16] := by
    simp only [emitControl, hins]
  have hasm : AsmAt s (L.entryL i) (movz (X 13) 0 0#16 :: []) := by rw [← hemit]; exact h.asm
  obtain ⟨S, hp, hg⟩ := regWrite_run hasm h.pc h.err (exec_movz0 s (X 13) (by decide) 0#16)
  have hterm : PVM.isTerminator (P.zeta i) = false := by rw [h.term, hins]; rfl
  have hct : c.term = false := by rw [h.ctx.2.2.2.1, hterm]
  refine ⟨1, by decide, seg_of_straight S (fun k hk => by
    have := h.exit k (by rw [hemit]; simpa using hk); exact this), ?_⟩
  simp only [InstrPost, h.free, hins, Spec.Pvm.exec_unlikely, hterm, Bool.not_false]
  refine atPvm_of (inv_frame h.inv S.frame (fun r hk => ?_)) ?_
  · rw [hg, if_neg]; rintro rfl; rcases hk with hk | hk <;> simp_all
  · have hc := h.cont hct
    have hca := h.ctx.2.2.2.2.1
    rw [hct] at hca
    rw [hp]
    rw [hemit] at hc
    simp only [Bool.not_false] at hca
    rw [← hca, hc]; simp [Layout.entry]

/-! ## `load_imm_jump` -/

theorem loadImmJump_ok (h : Hyps B exitStub L P i c s gas φ μ) (a : PVM.RegIdx) (x : UInt64)
    (y : Int) (hins : c.ins = .regImmOffset .loadImmJump a x y) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  set near := decide (L.code.length ≤ 2 ^ 20)
  have hemit : emitControl B.panicStub exitStub c =
      movConst (regMap a) x.toBitVec ++ jumpTo near (L.entryL i + 16#64) c.target := by
    simp only [emitControl, hins, h.layout, h.ci, near]
  have hasm : AsmAt s (L.entryL i)
      (movConst (regMap a) x.toBitVec ++ jumpTo near (L.entryL i + 16#64) c.target) := by
    rw [← hemit]; exact h.asm
  have hlen : (emitControl B.panicStub exitStub c).length = 4 + (jumpTo near (L.entryL i + 16#64) c.target).length := by
    rw [hemit]; simp [movConst]; omega
  have hr : resolveC P i c.ins = some (P.sjump i y) := by rw [hins]; rfl
  obtain ⟨hin, -, -⟩ := h.target hr
  -- φ_a := x
  obtain ⟨S1, p1, g1, k1⟩ := movConst_run (regMap_ne_31 a) hasm h.pc h.err
  have hi1 : Inv L (target.isa.run 4 s) gas (φ.set a x) μ :=
    inv_set h.inv S1.frame a x g1 (fun r _ hr => k1 r hr)
  -- the jump
  have hasm2 : AsmAt (target.isa.run 4 s) (L.entryL i + 16#64)
      (jumpTo near (L.entryL i + 16#64) c.target ++ []) := by
    have := AsmAt.of_frame S1.frame hasm.append_right
    simpa [movConst] using this
  have h16 : L.entryL i + 16#64 = L.entryL i + BitVec.ofNat 64 (4 * 4) := rfl
  have hjl := jumpTo_length_pos near (L.entryL i + 16#64) c.target
  have hR := reach_jump hasm2 (by rw [p1]) (S1.frame.2.2.trans h.err)
    (fun hn => by rw [h16]; exact h.near_ok (by rw [hlen]; omega) hin hn)
    (fun k hk => by
      have := h.exit (4 + k) (by rw [hlen]; omega)
      rwa [← ofNat_add4] at this)
  have hF2 := hR.2.2.2.1
  obtain ⟨hn, hseg, hp, -, hg⟩ := reach_prefix S1 (fun k hk => h.exit k (by rw [hlen]; omega)) hR
  have hterm : PVM.isTerminator (P.zeta i) = true := by rw [h.term, hins]; rfl
  refine post_of_reach_static h hr (Spec.Pvm.sjump_status P i y) ?_ hterm
    ⟨hn, hseg, hp, inv_frame hi1 (by rw [run_add]; exact hF2)
      (fun r hk => hg r (keep16 hk) (keep17 hk))⟩
  rw [h.free, hins, Spec.Pvm.exec_loadImmJump]; simp

end Recomp.Arm64.Control
