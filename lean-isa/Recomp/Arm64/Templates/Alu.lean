import Recomp.Arm64.Step
import Spec.Recomp.AluBv

/-!
# ARM64 ALU templates (group 2a)

Assembly-level templates for jam-lean's `threeRegAlu`, `twoRegImmAlu` and `twoRegAlu` rows, and
their template lemmas. jam-lean is used only through `Spec` (`Spec/Recomp/AluBv.lean`).
-/

namespace Recomp.Arm64

open RecompilerCore

/-! ## Instruction builders (LNSym's decoded forms) -/

/-- `ADD Xd, Xn, Xm` (shifted register, LSL #0, 64-bit, no flags). -/
def addReg (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- The template body for one ALU row (without the continuation). -/
def aluBody : PVM.Instr → List ArmInst
  | .threeReg .add64 a b d => [addReg (regMap d) (regMap a) (regMap b)]
  | _ => []

/-- The ALU template: the body, then continue at `contAddr`. -/
def emitAlu (c : Ctx) : List ArmInst :=
  let body := aluBody c.ins
  body ++ gotoFrom (c.layout.entryL c.i + BitVec.ofNat 64 (4 * body.length)) c.contAddr

/-! ## The generic ALU template theorem

Every ALU row's template is a straight-line body that writes only `X0`–`X15`, then `gotoFrom`.
`alu_template` turns a body lemma (`BodyOK`) and jam-lean's step (`hfree`, discharged per row
from the `Spec` layer) into the template obligation. -/

/-- The body computes `φ'` from `φ`: from any error-free state at `a` holding `φ` with `body`
    at `a`, it runs straight through, ends at `a + 4|body|` holding `φ'`, and leaves `X16`–`X31`
    alone. -/
def BodyOK (body : List ArmInst) (φ φ' : PVM.Regs) : Prop :=
  ∀ s a, AsmAt s a body → read_pc s = a → read_err s = StateError.None → RegsRel target s φ →
    Straight s a body.length (target.isa.run body.length s) ∧
      read_pc (target.isa.run body.length s) = a + BitVec.ofNat 64 (4 * body.length) ∧
      RegsRel target (target.isa.run body.length s) φ' ∧
      ∀ r : BitVec 5, 16 ≤ r.toNat → read_gpr 64 r (target.isa.run body.length s) = read_gpr 64 r s

/-- A frame keeps `MemRel`, the djump table words and the installed code. -/
theorem readByte_frame {s s' : ArmState} (h : Frame s s') (a : BitVec 64) :
    target.isa.readByte s' a = target.isa.readByte s a := h.2.1 a

theorem readWord_frame {s s' : ArmState} (h : Frame s s') (a : BitVec 64) :
    target.isa.readWord s' a = target.isa.readWord s a := by
  simp only [Isa.readWord, readByte_frame h]

theorem memRel_frame {L : Layout} {s s' : ArmState} {μ : PVM.Memory} (h : Frame s s')
    (hm : MemRel target L s μ) : MemRel target L s' μ :=
  ⟨fun a ha => (readByte_frame h _).trans (hm.1 a ha),
    fun k hk => (readByte_frame h _).trans (hm.2 k hk)⟩

/-- `Fixed` survives a frame that keeps the three base registers. -/
theorem fixed_frame {L : Layout} {s s' : ArmState} (h : Frame s s')
    (hb : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 22 → read_gpr 64 r s' = read_gpr 64 r s)
    (hf : Fixed target L s) : Fixed target L s' := by
  obtain ⟨hc, hd, h1, h2, h3, hcfg⟩ := hf
  refine ⟨CodeAt.of_frame h hc, fun k hk => (readWord_frame h _).trans (hd k hk), ?_, ?_, ?_, ?_⟩
  · exact (hb memBaseReg (by decide) (by decide)).trans h1
  · exact (hb permBaseReg (by decide) (by decide)).trans h2
  · exact (hb djumpBaseReg (by decide) (by decide)).trans h3
  · show read_err s' = _; exact h.2.2.trans hcfg

theorem alu_template {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (hctx : CtxFor L (B.panicStub L) P i c) (hterm : c.term = false)
    {body : List ArmInst} {φ φ' : PVM.Regs} {μ : PVM.Memory} (hne : body ≠ [])
    (hfree : P.freeStep i φ μ = (.cont, P.next i, φ', μ)) (hbody : BodyOK body φ φ')
    {s : ArmState} {gas : UInt64}
    (hasm : AsmAt s (L.entryL i)
      (body ++ gotoFrom (L.entryL i + BitVec.ofNat 64 (4 * body.length)) c.contAddr))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (body ++ gotoFrom (L.entryL i + BitVec.ofNat 64 (4 * body.length))
      c.contAddr).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  obtain ⟨hfix, hpc, hgas, hregs, hmem⟩ := hat
  obtain ⟨_, _, _, hzeta, hcont, _⟩ := hctx
  have hpc' : read_pc s = L.entryL i := hpc
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2
  -- the body
  obtain ⟨S1, p1, r1, k1⟩ := hbody s _ hasm.append_left hpc' herr hregs
  generalize hs1 : target.isa.run body.length s = s1 at S1 p1 r1 k1
  generalize hhere : L.entryL i + BitVec.ofNat 64 (4 * body.length) = here at hasm hexit p1
  -- the continuation
  have hasm2 : AsmAt s1 here (gotoFrom here c.contAddr) :=
    AsmAt.of_frame S1.frame (hhere ▸ hasm.append_right)
  obtain ⟨S2, p2, k2⟩ := goto_ok s1 here c.contAddr p1 (S1.frame.2.2.trans herr) hasm2
  generalize hm2 : (gotoFrom here c.contAddr).length = m2 at S2 p2 k2
  have S := S1.append (hhere ▸ S2)
  have hrun : target.isa.run (body.length + m2) s = target.isa.run m2 s1 := by
    rw [run_add, hs1]
  have hlen : (body ++ gotoFrom here c.contAddr).length = body.length + m2 := by simp [hm2]
  refine ⟨body.length + m2, ?_, ⟨fun k hk => ?_, fun k hk a ha => ?_⟩, ?_⟩
  · have : 0 < body.length := List.length_pos_iff.mpr hne
    omega
  · show read_pc _ ≠ _
    rw [(S.2 k (Nat.le_of_lt hk)).2 hk]
    exact hexit k (hlen ▸ hk)
  · exact readByte_frame (S.2 k hk).1 a
  · -- jam-lean's side: ▸ to `next i`, registers φ', memory μ
    have hT : PVM.isTerminator (P.zeta i) = false := hzeta ▸ hterm
    simp only [InstrPost, hfree, hT, Bool.not_false]
    rw [hrun]
    have hF : Frame s (target.isa.run m2 s1) := S1.frame.trans S2.frame
    have hkeep : ∀ r : BitVec 5, 16 < r.toNat →
        read_gpr 64 r (target.isa.run m2 s1) = read_gpr 64 r s := fun r hr =>
      (k2 r (fun e => by subst e; simp at hr)).trans (k1 r (by omega))
    refine ⟨fixed_frame hF (fun r h1 _ => hkeep r (by omega)) hfix, ?_, ?_, ?_, memRel_frame hF hmem⟩
    · show read_pc _ = _
      rw [p2, hcont, hterm]; rfl
    · show read_gpr 64 gasReg _ = _
      rw [hkeep gasReg (by decide)]; exact hgas
    · intro k
      show read_gpr 64 (regMap k) _ = _
      rw [k2 _ (regMap_ne_of_ge (by decide) |>.symm |> fun h e => h e.symm)]
      exact r1 k

/-! ## Rows -/

theorem exec_addReg (s : ArmState) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (addReg d n m) s = regStep s d (read_gpr 64 n s + read_gpr 64 m s) := by
  simp only [addReg, exec_inst, DPR.exec_add_sub_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, fst_AddWithCarry_eq_add, regStep]


/-- A one-instruction body that writes `u` to φ_d's register. -/
theorem bodyOK_one {x : ArmInst} {φ : PVM.Regs} {d : PVM.RegIdx} {u : UInt64}
    (hx : ∀ s, RegsRel target s φ → exec_inst x s = regStep s (regMap d) u.toBitVec) :
    BodyOK [x] φ (φ.set d u) := by
  intro s a hasm hpc herr hregs
  have hs : stepi s = regStep s (regMap d) u.toBitVec :=
    (step_asm hasm hpc herr).trans (hx s hregs)
  have hpc0 : read_pc s = a + BitVec.ofNat 64 (4 * 0) := by simp [hpc]
  refine ⟨?_, ?_, fun k => ?_, fun r hr => ?_⟩
  · exact (Straight.zero hpc).snoc hpc0 (hs ▸ regStep_frame _ _ _)
  · show read_pc (stepi s) = _
    rw [hs, regStep_pc, hpc]; simp
  · show read_gpr 64 (regMap k) (stepi s) = _
    rw [hs, regStep_gpr, Spec.Pvm.regs_get_set]
    by_cases h : k = d
    · subst h; simp
    · rw [if_neg (fun e => h (regMap_injective e)), if_neg h]; exact hregs k
  · show read_gpr 64 r (stepi s) = _
    rw [hs, regStep_gpr, if_neg (regMap_ne_of_ge (by omega) |> fun h e => h e.symm)]

/-- **`add_64`.** For every context the compiler can produce for `add_64 a b d`, `emitAlu c`
    placed at `entryL i` runs one gas-free Ψ₁ step: within a segment it reaches `entryL (next i)`
    with φ_d := φ_a + φ_b, everything else unchanged. `hexit` is the open interface point (A):
    the template's own addresses are not the return address. -/
theorem add64_template {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (a b d : PVM.RegIdx) (hins : c.ins = .threeReg .add64 a b d)
    (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hci : c.i = i := hctx.1
  have hcl : c.layout = L := hctx.2.1
  have hdec : P.decode i = some (.threeReg .add64 a b d) := hins ▸ hctx.2.2.1
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_threeReg P i _ a b d hdec
  have hemit : emitAlu c = [addReg (regMap d) (regMap a) (regMap b)] ++
      gotoFrom (L.entryL i + BitVec.ofNat 64 (4 * [addReg (regMap d) (regMap a) (regMap b)].length))
        c.contAddr := by
    simp only [emitAlu, aluBody, hins, hci, hcl]
  rw [hemit] at hasm hexit
  refine alu_template hctx hterm (by simp) (Spec.Pvm.freeStep_threeReg P i φ μ .add64 a b d hdec)
    (bodyOK_one fun s hregs => ?_) hasm hat hexit
  have h31 : ∀ k : PVM.RegIdx, regMap k ≠ 31#5 := fun k => regMap_ne_of_ge (by decide)
  rw [exec_addReg s _ _ _ (h31 d) (h31 a) (h31 b), Spec.Pvm.row_add64_bv]
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [ha, hb]

/-- The rows covered so far. -/
def AluRows (ins : PVM.Instr) : Prop := ∃ a b d, ins = .threeReg .add64 a b d

/-- **`add_64`, statement.** For every backend `B` (only its stubs and panic stub appear) and every
    context the compiler can produce for an `add_64`, `emitAlu` placed at `entryL i` implements
    one gas-free Ψ₁ step. -/
def add64_templateOKAsm : Prop := ∀ B : Backend, TemplateOKAsmOn B AluRows emitAlu

end Recomp.Arm64
