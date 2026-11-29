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
  disj : LayoutDisjoint L
  cc : ControlCtxOK L (B.panicStub L) (exitStub L)
  panic : PanicOK L (B.panicStub L)
  exitOK : ExitOK L (exitStub L)
  asm : AsmAt s (L.entryL i) (emitControl B.panicStub exitStub c)
  atPvm : AtPvm target L s i gas true φ μ

variable {B : Backend} {exitStub : Layout → BitVec 64} {L : Layout} {P : PVM.Program} {i : Nat}
  {c : Ctx} {s : ArmState} {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}

namespace Hyps

theorem pc (h : Hyps B exitStub L P i c s gas φ μ) : read_pc s = L.entryL i := h.atPvm.2.1

theorem err (h : Hyps B exitStub L P i c s gas φ μ) : read_err s = StateError.None :=
  h.atPvm.1.2.2.2.2.2.2.2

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
    (hr : staticResolve P i c.ins = some r) :
    L.InCode c.target ∧ (r.1 = .cont → c.target ≠ B.panicStub L) ∧
      c.target = if r.1 = .cont then L.entryC r.2 else B.panicStub L :=
  ⟨(h.ctx.2.2.2.2.2.1 r hr).2.2, (h.ctx.2.2.2.2.2.1 r hr).2.1, (h.ctx.2.2.2.2.2.1 r hr).1⟩

theorem near_ok (h : Hyps B exitStub L P i c s gas φ μ) {t : BitVec 64} {k : Nat}
    (hk : k < (emitControl B.panicStub exitStub c).length) (ht : L.InCode t)
    (hn : decide (L.code.length ≤ 2 ^ 20) = true) :
    NearOK L.codeBase (L.entryL i + BitVec.ofNat 64 (4 * k)) t :=
  nearOK_of (of_decide_eq_true hn) h.inCode hk (h.ctx.2.2.2.2.2.2.1).2 ht

theorem near_ok0 (h : Hyps B exitStub L P i c s gas φ μ) {t : BitVec 64}
    (hl : 0 < (emitControl B.panicStub exitStub c).length) (ht : L.InCode t)
    (hn : decide (L.code.length ≤ 2 ^ 20) = true) : NearOK L.codeBase (L.entryL i) t := by
  have := h.near_ok hl ht hn
  simpa using this

end Hyps

/-- From a `Reach` to the static target of a terminator that leaves φ, μ unchanged, to
    `InstrPost`: ▸ at `entryC b`, or ☇ through the panic stub. -/
theorem post_of_reach_static (h : Hyps B exitStub L P i c s gas φ μ) {n : Nat}
    {φ' : PVM.Regs} {r : PVM.Status × Nat}
    (hr : staticResolve P i c.ins = some r) (hst : r.1 = .cont ∨ r.1 = .panic)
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
  have hr : staticResolve P i c.ins = some (P.sjump i x) := by rw [hins]; rfl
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
  have hr : staticResolve P i c.ins = some (P.sjump i (P.next i)) := by rw [hins]; rfl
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
    (fun hn => h.near_ok0 (by rw [hemit]; exact jumpTo_length_pos _ _ _) h.cc.1 hn)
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
  have hr : staticResolve P i c.ins = some (P.sjump i y) := by rw [hins]; rfl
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

/-! ## Conditional branches -/

theorem immCond_neg (op : PVM.RegImmOffsetOp) (hop : op ≠ .loadImmJump) (s : ArmState) :
    ConditionHolds (negCond (immCond op)) s = !ConditionHolds (immCond op) s := by
  cases op <;> first | exact absurd rfl hop | simp [negCond, immCond, ConditionHolds, BitVec.lsb]
theorem regCond_neg (op : PVM.TwoRegOffsetOp) (s : ArmState) :
    ConditionHolds (negCond (regCond op)) s = !ConditionHolds (regCond op) s := by
  cases op <;> simp [negCond, regCond, ConditionHolds, BitVec.lsb]

theorem cmpFlags_of {s' : ArmState} {p : PState} {x y : BitVec 64}
    (hp : p = (AddWithCarry x (~~~y) 1#1).2)
    (hn : read_flag .N s' = p.n) (hz : read_flag .Z s' = p.z) (hc : read_flag .C s' = p.c)
    (hv : read_flag .V s' = p.v) : CmpFlags s' x y := by
  subst hp; exact ⟨hn, hz, hc, hv⟩

theorem immCond_holds {s : ArmState} {a x : BitVec 64} (h : CmpFlags s a x)
    (op : PVM.RegImmOffsetOp) (hop : op ≠ .loadImmJump) :
    ConditionHolds (immCond op) s = Spec.Recomp.immCondBv op a x := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := cond_of_cmp h
  cases op
  · exact absurd rfl hop
  all_goals simp only [immCond, Spec.Recomp.immCondBv]
  · exact c1
  · exact c2
  · exact c3
  · exact c6
  · exact c4
  · exact c5
  · exact c7
  · exact c10
  · exact c8
  · exact c9

theorem regCond_holds {s : ArmState} {a b : BitVec 64} (h : CmpFlags s a b)
    (op : PVM.TwoRegOffsetOp) :
    ConditionHolds (regCond op) s = Spec.Recomp.regCondBv op a b := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := cond_of_cmp h
  cases op <;> simp only [regCond, Spec.Recomp.regCondBv]
  · exact c1
  · exact c2
  · exact c3
  · exact c7
  · exact c4
  · exact c8

/-- The end of a static conditional branch: from a reach to `if cb then target else els`, with
    jam-lean's `branch i y cb`, to `InstrPost`. -/
theorem post_branch (h : Hyps B exitStub L P i c s gas φ μ) {n : Nat} {y : Int} {cb : Bool}
    (hr : staticResolve P i c.ins = some (P.branch i y true))
    (hfree : P.freeStep i φ μ = ((P.branch i y cb).1, (P.branch i y cb).2, φ, μ))
    (hterm : PVM.isTerminator (P.zeta i) = true)
    (hR : 0 < n ∧ Segment target L s n ∧
      read_pc (target.isa.run n s) =
        (if cb then c.target else if c.target = B.panicStub L then B.panicStub L else c.contAddr) ∧
      Inv L (target.isa.run n s) gas φ μ) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  obtain ⟨hn, hseg, hp, hi⟩ := hR
  obtain ⟨-, hne, ht⟩ := h.target hr
  have hct : c.term = true := by rw [h.ctx.2.2.2.1, hterm]
  have hca : c.contAddr = L.entryC (P.next i) := by
    have := h.ctx.2.2.2.2.1; rw [hct] at this; simpa [Layout.entry] using this
  rcases Spec.Pvm.branch_status P i y true with hc | hc
  · -- both ends start blocks: to b or to the next instruction
    have hb := Spec.Recomp.branch_of_cont P i y cb hc
    have htp : c.target ≠ B.panicStub L := hne hc
    rw [if_pos hc] at ht
    refine ⟨n, hn, hseg, ?_⟩
    simp only [InstrPost, hfree, hb, hterm, Bool.not_true]
    cases cb
    · simp only [Bool.false_eq_true, ite_false]
      refine atPvm_of hi ?_
      rw [hp]; simp only [Bool.false_eq_true, ite_false, if_neg htp, hca]; rfl
    · simp only [ite_true]
      refine atPvm_of hi ?_
      rw [hp]; simp only [ite_true, ht]; rfl
  · -- a resolution panics: both arms are the panic stub
    have hb := Spec.Recomp.branch_of_panic P i y cb hc
    rw [if_neg (by rw [hc]; decide)] at ht
    have hp' : read_pc (target.isa.run n s) = B.panicStub L := by
      rw [hp]; cases cb <;> simp [ht]
    obtain ⟨n', hn', hseg', hat⟩ := panic_of h.panic hn hseg hp' hi
    refine ⟨n', hn', hseg', ?_⟩
    simp only [InstrPost, hfree, hb]
    exact hat

/-- The `else` arm's address is a code address. -/
theorem els_inCode (h : Hyps B exitStub L P i c s gas φ μ) (hct : c.term = true) :
    L.InCode (if c.target = B.panicStub L then B.panicStub L else c.contAddr) := by
  split
  · exact h.cc.1
  · exact h.ctx.2.2.2.2.2.2.2.1 hct

theorem branchImm_ok (h : Hyps B exitStub L P i c s gas φ μ) (op : PVM.RegImmOffsetOp)
    (hop : op ≠ .loadImmJump) (a : PVM.RegIdx) (x : UInt64) (y : Int)
    (hins : c.ins = .regImmOffset op a x y) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  set near := decide (L.code.length ≤ 2 ^ 20)
  set els := if c.target = B.panicStub L then B.panicStub L else c.contAddr
  have hemit : emitControl B.panicStub exitStub c =
      movConst (X 14) x.toBitVec ++ ([cmpReg (regMap a) (X 14)] ++
        branch2 near (L.entryL i + 20#64) (immCond op) c.target els) := by
    simp only [emitControl, hins, h.layout, h.ci, near, els]
    cases op <;> first | exact absurd rfl hop | rfl
  have hasm : AsmAt s (L.entryL i) (movConst (X 14) x.toBitVec ++ ([cmpReg (regMap a) (X 14)] ++
      (branch2 near (L.entryL i + 20#64) (immCond op) c.target els ++ []))) := by
    rw [List.append_nil, ← hemit]; exact h.asm
  have hlen : (emitControl B.panicStub exitStub c).length =
      5 + (branch2 near (L.entryL i + 20#64) (immCond op) c.target els).length := by
    rw [hemit]; simp [movConst]; omega
  have hterm : PVM.isTerminator (P.zeta i) = true := by
    rw [h.term, hins]; simp [Spec.Recomp.ctrlTerm]
  have hct : c.term = true := by rw [h.ctx.2.2.2.1, hterm]
  have hr : staticResolve P i c.ins = some (P.branch i y true) := by
    rw [hins]; cases op <;> first | exact absurd rfl hop | rfl
  obtain ⟨hin, -, -⟩ := h.target hr
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans h.err
  -- X14 := x
  obtain ⟨S1, p1, g1, k1⟩ := movConst_run (by decide) hasm h.pc h.err
  -- CMP φ_a, X14
  have hasm2 := AsmAt.of_frame S1.frame hasm.append_right
  rw [show L.entryL i + BitVec.ofNat 64 (4 * (movConst (X 14) x.toBitVec).length) =
    L.entryL i + BitVec.ofNat 64 16 by simp [movConst]] at hasm2
  obtain ⟨S2, p2, g2, fn, fz, fc, fv⟩ := flagWrite_run hasm2 p1 (herr' S1.frame)
    (exec_cmpReg _ _ _ (regMap_ne_31 a) (by decide))
  have hregA : read_gpr 64 (regMap a) (target.isa.run 4 s) = (φ.get a).toBitVec := by
    rw [k1 _ (regMap_ne_of_ge (by decide))]; exact h.inv.2.2.1 a
  have hcf : CmpFlags (target.isa.run 1 (target.isa.run 4 s)) (φ.get a).toBitVec x.toBitVec :=
    cmpFlags_of (by rw [hregA, g1]) fn fz fc fv
  -- the branch
  have hasm3 := AsmAt.of_frame S2.frame hasm2.tail
  have h20 : L.entryL i + BitVec.ofNat 64 16 + 4#64 = L.entryL i + 20#64 := by addr_eq
  rw [h20] at hasm3 p2
  have hl2 := branch2_length near (L.entryL i + 20#64) (immCond op) c.target els
  obtain ⟨n3, hR3⟩ := branch2_reach hasm3 p2 (herr' (S1.frame.trans S2.frame))
    (immCond_neg op hop _)
    (fun hn => ⟨by
        rw [show L.entryL i + 20#64 = L.entryL i + BitVec.ofNat 64 (4 * 5) by rfl]
        exact h.near_ok (by rw [hlen, hl2, show near = true from hn]; decide) hin hn,
      by
        rw [show L.entryL i + 20#64 + 4#64 = L.entryL i + BitVec.ofNat 64 (4 * 6) by addr_eq]
        exact h.near_ok (by rw [hlen, hl2, show near = true from hn]; decide)
          (els_inCode h hct) hn⟩)
    (fun k hk => by
      have := h.exit (5 + k) (by rw [hlen]; omega)
      rwa [show L.entryL i + BitVec.ofNat 64 (4 * (5 + k)) = L.entryL i + 20#64 +
        BitVec.ofNat 64 (4 * k) by addr_eq] at this)
  -- assemble
  have S12 : Straight s (L.entryL i) 5 (target.isa.run 5 s) := by
    have := Straight.append S1 (Straight.cast S2 (by addr_eq))
    rw [show target.isa.run 5 s = target.isa.run 1 (target.isa.run 4 s) from run_add 4 1 s]
    exact this
  have hk12 : ∀ r, r ≠ X 16 → r ≠ X 17 → Kept r →
      read_gpr 64 r (target.isa.run 5 s) = read_gpr 64 r s := by
    intro r _ _ hk
    rw [show target.isa.run 5 s = target.isa.run 1 (target.isa.run 4 s) by rw [← run_add]]
    rw [g2, k1 r (by rintro rfl; rcases hk with hk | hk <;> simp_all)]
  rw [show target.isa.run 1 (target.isa.run 4 s) = target.isa.run 5 s by rw [← run_add]] at hR3
  obtain ⟨hn, hseg, hp, hF, hg⟩ := reach_prefix S12 (fun k hk => h.exit k (by rw [hlen]; omega)) hR3
  refine post_branch h hr (cb := Spec.Recomp.immCondBv op (φ.get a).toBitVec x.toBitVec) ?_ hterm
    ⟨hn, hseg, ?_, inv_frame h.inv (S12.frame.trans (by rw [run_add] at hF ⊢; exact hR3.2.2.2.1))
      (fun r hk => (hg r (keep16 hk) (keep17 hk)).trans (hk12 r (keep16 hk) (keep17 hk) hk))⟩
  · rw [h.free, hins, Spec.Pvm.exec_branchImm P i φ μ op hop, Spec.Recomp.regImmBranchCond_bv]
  · rw [hp]
    have e := immCond_holds hcf op hop
    rw [show target.isa.run 1 (target.isa.run 4 s) = target.isa.run 5 s by rw [← run_add]] at e
    rw [e]

theorem branchReg_ok (h : Hyps B exitStub L P i c s gas φ μ) (op : PVM.TwoRegOffsetOp)
    (a b : PVM.RegIdx) (y : Int) (hins : c.ins = .twoRegOffset op a b y) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  set near := decide (L.code.length ≤ 2 ^ 20)
  set els := if c.target = B.panicStub L then B.panicStub L else c.contAddr
  have hemit : emitControl B.panicStub exitStub c =
      [cmpReg (regMap a) (regMap b)] ++
        branch2 near (L.entryL i + 4#64) (regCond op) c.target els := by
    simp only [emitControl, hins, h.layout, h.ci, near, els]
  have hasm : AsmAt s (L.entryL i) (cmpReg (regMap a) (regMap b) ::
      (branch2 near (L.entryL i + 4#64) (regCond op) c.target els ++ [])) := by
    rw [List.append_nil]; have := h.asm; rw [hemit] at this; exact this
  have hlen : (emitControl B.panicStub exitStub c).length =
      1 + (branch2 near (L.entryL i + 4#64) (regCond op) c.target els).length := by
    rw [hemit]; simp; omega
  have hterm : PVM.isTerminator (P.zeta i) = true := by
    rw [h.term, hins]; simp [Spec.Recomp.ctrlTerm]
  have hct : c.term = true := by rw [h.ctx.2.2.2.1, hterm]
  have hr : staticResolve P i c.ins = some (P.branch i y true) := by rw [hins]; rfl
  obtain ⟨hin, -, -⟩ := h.target hr
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans h.err
  -- CMP φ_a, φ_b
  obtain ⟨S1, p1, g1, fn, fz, fc, fv⟩ := flagWrite_run hasm h.pc h.err
    (exec_cmpReg _ _ _ (regMap_ne_31 a) (regMap_ne_31 b))
  have hcf : CmpFlags (target.isa.run 1 s) (φ.get a).toBitVec (φ.get b).toBitVec :=
    have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := h.inv.2.2.1 a
    have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := h.inv.2.2.1 b
    cmpFlags_of (by rw [ha, hb]) fn fz fc fv
  -- the branch
  have hasm2 := AsmAt.of_frame S1.frame hasm.tail
  have hl2 := branch2_length near (L.entryL i + 4#64) (regCond op) c.target els
  obtain ⟨n2, hR2⟩ := branch2_reach hasm2 p1 (herr' S1.frame) (regCond_neg op _)
    (fun hn => ⟨by
        rw [show L.entryL i + 4#64 = L.entryL i + BitVec.ofNat 64 (4 * 1) by rfl]
        exact h.near_ok (by rw [hlen, hl2, show near = true from hn]; decide) hin hn,
      by
        rw [show L.entryL i + 4#64 + 4#64 = L.entryL i + BitVec.ofNat 64 (4 * 2) by addr_eq]
        exact h.near_ok (by rw [hlen, hl2, show near = true from hn]; decide)
          (els_inCode h hct) hn⟩)
    (fun k hk => by
      have := h.exit (1 + k) (by rw [hlen]; omega)
      rwa [show L.entryL i + BitVec.ofNat 64 (4 * (1 + k)) = L.entryL i + 4#64 +
        BitVec.ofNat 64 (4 * k) by addr_eq] at this)
  obtain ⟨hn, hseg, hp, hF, hg⟩ := reach_prefix S1 (fun k hk => h.exit k (by rw [hlen]; omega)) hR2
  refine post_branch h hr (cb := Spec.Recomp.regCondBv op (φ.get a).toBitVec (φ.get b).toBitVec)
    ?_ hterm ⟨hn, hseg, ?_, inv_frame h.inv (by rw [run_add]; exact S1.frame.trans hR2.2.2.2.1)
      (fun r hk => (hg r (keep16 hk) (keep17 hk)).trans (g1 r))⟩
  · rw [h.free, hins, Spec.Pvm.exec_twoRegOffset, Spec.Recomp.twoRegBranchCond_bv]
  · rw [hp, regCond_holds hcf op]

/-! ## `ecalli` -/

theorem ecalli_ok (h : Hyps B exitStub L P i c s gas φ μ) (x : UInt64)
    (hins : c.ins = .oneImm .ecalli x) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  set near := decide (L.code.length ≤ 2 ^ 20)
  have hemit : emitControl B.panicStub exitStub c =
      movConst (X 14) x.toBitVec ++ (movz (X 13) 0 5#16 :: (movConst (X 15) (BitVec.ofNat 64 i) ++
        (jumpTo near (L.entryL i + 36#64) (exitStub L) ++ []))) := by
    simp only [emitControl, hins, h.layout, h.ci, near, List.append_nil, List.singleton_append,
      List.append_assoc, List.cons_append, List.nil_append]
  have hasm := h.asm
  rw [hemit] at hasm
  have hjl := jumpTo_length_pos near (L.entryL i + 36#64) (exitStub L)
  have hlen : (emitControl B.panicStub exitStub c).length =
      9 + (jumpTo near (L.entryL i + 36#64) (exitStub L)).length := by
    rw [hemit]; simp [movConst]; omega
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun hF => hF.2.2.trans h.err
  -- X14 := x
  obtain ⟨S1, p1, g1, k1⟩ := movConst_run (by decide) hasm h.pc h.err
  -- X13 := 5
  have hasm2 := AsmAt.of_frame S1.frame hasm.append_right
  rw [show L.entryL i + BitVec.ofNat 64 (4 * (movConst (X 14) x.toBitVec).length) =
    L.entryL i + BitVec.ofNat 64 16 by simp [movConst]] at hasm2
  obtain ⟨S2, p2, g2⟩ := regWrite_run hasm2 p1 (herr' S1.frame) (exec_movz0 _ (X 13) (by decide) 5#16)
  -- X15 := ı
  have hasm3 := AsmAt.of_frame S2.frame hasm2.tail
  have F12 := S1.frame.trans S2.frame
  obtain ⟨S3, p3, g3, k3⟩ := movConst_run (by decide) hasm3 p2 (herr' F12)
  -- the jump to the exit stub
  have hasm4 := AsmAt.of_frame S3.frame hasm3.append_right
  have F13 := F12.trans S3.frame
  have h36 : L.entryL i + BitVec.ofNat 64 16 + 4#64 +
      BitVec.ofNat 64 (4 * (movConst (X 15) (BitVec.ofNat 64 i)).length) = L.entryL i + 36#64 := by
    simp only [movConst, List.length_cons, List.length_nil]; addr_eq
  rw [h36] at hasm4
  have hR := reach_jump hasm4 (by rw [p3]; addr_eq) (herr' F13)
    (fun hn => by
      rw [show L.entryL i + 36#64 = L.entryL i + BitVec.ofNat 64 (4 * 9) by rfl]
      exact h.near_ok (by rw [hlen]; omega) h.cc.2 hn)
    (fun k hk => by
      have := h.exit (9 + k) (by rw [hlen]; omega)
      rwa [show L.entryL i + BitVec.ofNat 64 (4 * (9 + k)) = L.entryL i + 36#64 +
        BitVec.ofNat 64 (4 * k) by addr_eq] at this)
  -- assemble the prefix
  have e9 : target.isa.run 9 s = target.isa.run 4 (target.isa.run 1 (target.isa.run 4 s)) := by
    rw [← run_add, ← run_add]
  have S9 : Straight s (L.entryL i) 9 (target.isa.run 9 s) := by
    rw [e9]
    exact Straight.append (Straight.append S1 (Straight.cast S2 (by addr_eq)))
      (Straight.cast S3 (by addr_eq))
  rw [← e9] at hR g3 k3
  have hk9 : ∀ r, r ≠ X 13 → r ≠ X 14 → r ≠ X 15 →
      read_gpr 64 r (target.isa.run 9 s) = read_gpr 64 r s := by
    intro r h13 h14 h15
    rw [k3 r h15, g2, if_neg h13, k1 r h14]
  have hx14 : read_gpr 64 (X 14) (target.isa.run 9 s) = x.toBitVec := by
    rw [k3 _ (by decide), g2, if_neg (by decide), g1]
  have hx13 : read_gpr 64 (X 13) (target.isa.run 9 s) = 5#64 := by
    rw [k3 _ (by decide), g2, if_pos rfl]; decide
  obtain ⟨hn, hseg, hp, hF, hg⟩ := reach_prefix S9 (fun k hk => h.exit k (by rw [hlen]; omega)) hR
  have hterm : PVM.isTerminator (P.zeta i) = false := by rw [h.term, hins]; rfl
  have hi : Inv L (target.isa.run (9 + (jumpTo near (L.entryL i + 36#64) (exitStub L)).length) s)
      gas φ μ := by
    refine inv_frame h.inv (by rw [run_add]; exact S9.frame.trans hR.2.2.2.1) (fun r hk => ?_)
    rw [hg r (keep16 hk) (keep17 hk)]
    apply hk9 <;> rintro rfl <;> rcases hk with hk | hk <;> simp_all
  have hpost := exit_of (r := ⟨.host x, i, gas, true, φ, μ⟩) h.exitOK hn hseg hp hi
    (by rw [hg _ (by decide) (by decide), hx13]; rfl)
    (by rw [hg _ (by decide) (by decide), hx14]; rfl)
    (by rw [hg _ (by decide) (by decide), g3])
    rfl
  obtain ⟨n', hn', hseg', hat⟩ := hpost
  refine ⟨n', hn', hseg', ?_⟩
  simp only [InstrPost, h.free, hins, Spec.Pvm.exec_ecalli, hterm, Bool.false_and, Bool.not_false]
  exact hat

end Recomp.Arm64.Control
