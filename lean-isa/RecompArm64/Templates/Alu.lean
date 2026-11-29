import RecompArm64.Step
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

/-- `SUB Xd, Xn, Xm` (shifted register, LSL #0, 64-bit, no flags). -/
def subReg (d n m : BitVec 5) : ArmInst :=
  .DPR (.Add_sub_shifted_reg
    { sf := 1#1, op := 1#1, S := 0#1, shift := 0#2, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- The logical shifted-register group, LSL #0, 64-bit: `opc`/`N` select AND, BIC, ORR, ORN,
    EOR, EON. -/
def logReg (opc : BitVec 2) (N : BitVec 1) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Logical_shifted_reg
    { sf := 1#1, opc := opc, shift := 0#2, N := N, Rm := m, imm6 := 0#6, Rn := n, Rd := d })

/-- `MADD Xd, Xn, Xm, Xa` (64-bit): `Xa + Xn·Xm`. With `Xa = XZR` this is `MUL`. -/
def madd (d n m a : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_three_source
    { sf := 1#1, op54 := 0#2, op31 := 0#3, Rm := m, o0 := 0#1, Ra := a, Rn := n, Rd := d })

/-- `LSLV`/`LSRV`/`ASRV`/`RORV Xd, Xn, Xm` (64-bit), by `opcode`. -/
def shiftV (opcode : BitVec 6) (d n m : BitVec 5) : ArmInst :=
  .DPR (.Data_processing_two_source { sf := 1#1, S := 0#1, Rm := m, opcode := opcode, Rn := n, Rd := d })

/-- The zero register as a source. -/
def xzr : BitVec 5 := 31#5

/-- The template body for one ALU row (without the continuation). Empty for rows not yet
    covered (they are excluded by `AluRows`). -/
def aluBody : PVM.Instr → List ArmInst
  | .threeReg .add64 a b d => [addReg (regMap d) (regMap a) (regMap b)]
  | .threeReg .sub64 a b d => [subReg (regMap d) (regMap a) (regMap b)]
  | .threeReg .mul64 a b d => [madd (regMap d) (regMap a) (regMap b) xzr]
  | .threeReg .and a b d => [logReg 0 0 (regMap d) (regMap a) (regMap b)]
  | .threeReg .andInv a b d => [logReg 0 1 (regMap d) (regMap a) (regMap b)]
  | .threeReg .or a b d => [logReg 1 0 (regMap d) (regMap a) (regMap b)]
  | .threeReg .orInv a b d => [logReg 1 1 (regMap d) (regMap a) (regMap b)]
  | .threeReg .xor a b d => [logReg 2 0 (regMap d) (regMap a) (regMap b)]
  | .threeReg .xnor a b d => [logReg 2 1 (regMap d) (regMap a) (regMap b)]
  | .threeReg .shloL64 a b d => [shiftV 0b001000#6 (regMap d) (regMap a) (regMap b)]
  | .threeReg .shloR64 a b d => [shiftV 0b001001#6 (regMap d) (regMap a) (regMap b)]
  | .threeReg .rotR64 a b d => [shiftV 0b001011#6 (regMap d) (regMap a) (regMap b)]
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

theorem exec_subReg (s : ArmState) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (subReg d n m) s) d (read_gpr 64 n s - read_gpr 64 m s) := by
  have : exec_inst (subReg d n m) s = regStep s d (read_gpr 64 n s - read_gpr 64 m s) := by
    simp only [subReg, exec_inst, DPR.exec_add_sub_shifted_reg]
    simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, fst_AddWithCarry_eq_sub_neg, regStep]
  rw [this]; exact regWrite_regStep _ _ _

theorem exec_logReg (s : ArmState) (opc : BitVec 2) (N : BitVec 1) (d n m : BitVec 5)
    (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) (hopc : opc = 0#2 ∨ opc = 1#2 ∨ opc = 2#2) (hN : N = 0#1 ∨ N = 1#1) :
    RegWrite s (exec_inst (logReg opc N d n m) s) d
      (DPR.exec_logical_shifted_reg_op (DPR.decode_op opc N) (read_gpr 64 n s) (read_gpr 64 m s)).1 := by
  have : exec_inst (logReg opc N d n m) s = regStep s d
      (DPR.exec_logical_shifted_reg_op (DPR.decode_op opc N) (read_gpr 64 n s) (read_gpr 64 m s)).1 := by
    rcases hopc with rfl | rfl | rfl <;> rcases hN with rfl | rfl <;>
    simp [logReg, exec_inst, DPR.exec_logical_shifted_reg, DPR.decode_op,
      DPR.exec_logical_shifted_reg_op, read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift,
      shift_reg, regStep]
  rw [this]; exact regWrite_regStep _ _ _

theorem exec_madd (s : ArmState) (d n m a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    RegWrite s (exec_inst (madd d n m a) s) d (read_gpr_zr 64 a s + read_gpr 64 n s * read_gpr 64 m s) := by
  have : exec_inst (madd d n m a) s = write_pc (read_pc (write_gpr 64 d (read_gpr_zr 64 a s + read_gpr 64 n s * read_gpr 64 m s) s) + 4#64) (write_gpr 64 d (read_gpr_zr 64 a s + read_gpr 64 n s * read_gpr 64 m s) s) := by
    simp only [madd, exec_inst, DPR.exec_data_processing_three_source]
    simp [DPR.exec_data_processing_madd, read_gpr_zr, write_gpr_zr, hd, hn, hm]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem amount_toNat (y : BitVec 64) : (BitVec.ofInt 6 (y.toInt % (64 : Nat))).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_ofInt]
  rw [BitVec.toInt_eq_toNat_cond]
  have := y.isLt
  split <;> omega

theorem exec_shiftV (s : ArmState) (opcode : BitVec 6) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5)
    (hop : opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨ opcode = 0b001011#6) :
    RegWrite s (exec_inst (shiftV opcode d n m) s) d
      (shift_reg (read_gpr 64 n s) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 ((read_gpr 64 m s).toInt % (64 : Nat)))) := by
  have : exec_inst (shiftV opcode d n m) s = write_pc (read_pc (write_gpr 64 d (shift_reg (read_gpr 64 n s) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 ((read_gpr 64 m s).toInt % (64 : Nat)))) s) + 4#64) (write_gpr 64 d (shift_reg (read_gpr 64 n s) (decode_shift (opcode.extractLsb' 0 2))
        (BitVec.ofInt 6 ((read_gpr 64 m s).toInt % (64 : Nat)))) s) := by
    rcases hop with rfl | rfl | rfl | rfl <;>
    simp [shiftV, exec_inst, DPR.exec_data_processing_two_source, DPR.exec_data_processing_shift, read_gpr_zr, write_gpr_zr, hd, hn, hm]
  rw [this]; exact regWrite_gpr_pc _ _ _

theorem exec_addReg (s : ArmState) (d n m : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hm : m ≠ 31#5) :
    exec_inst (addReg d n m) s = regStep s d (read_gpr 64 n s + read_gpr 64 m s) := by
  simp only [addReg, exec_inst, DPR.exec_add_sub_shifted_reg]
  simp [read_gpr_zr, write_gpr_zr, hd, hn, hm, decode_shift, shift_reg, fst_AddWithCarry_eq_add, regStep]


/-- A one-instruction body that writes `u` to φ_d's register. -/
theorem bodyOK_one {x : ArmInst} {φ : PVM.Regs} {d : PVM.RegIdx} {u : UInt64}
    (hx : ∀ s, RegsRel target s φ → RegWrite s (exec_inst x s) (regMap d) u.toBitVec) :
    BodyOK [x] φ (φ.set d u) := by
  intro s a hasm hpc herr hregs
  have hs : stepi s = exec_inst x s := step_asm hasm hpc herr
  obtain ⟨hF, hP, hG⟩ := hx s hregs
  rw [← hs] at hF hP hG
  have hpc0 : read_pc s = a + BitVec.ofNat 64 (4 * 0) := by simp [hpc]
  refine ⟨?_, ?_, fun k => ?_, fun r hr => ?_⟩
  · exact (Straight.zero hpc).snoc hpc0 hF
  · show read_pc (stepi s) = _
    rw [hP, hpc]; simp
  · show read_gpr 64 (regMap k) (stepi s) = _
    rw [hG, Spec.Pvm.regs_get_set]
    by_cases h : k = d
    · subst h; simp
    · rw [if_neg (fun e => h (regMap_injective e)), if_neg h]; exact hregs k
  · show read_gpr 64 r (stepi s) = _
    rw [hG, if_neg (regMap_ne_of_ge (by omega) |> fun h e => h e.symm)]

theorem regMap_ne_31 (k : PVM.RegIdx) : regMap k ≠ 31#5 := regMap_ne_of_ge (by decide)

/-- The template theorem for every three-register row whose body meets `BodyOK` with jam-lean's
    result. -/
theorem threeReg_template (op : PVM.ThreeRegOp)
    (hne : ∀ a b d, aluBody (.threeReg op a b d) ≠ [])
    (hbody : ∀ a b d φ, BodyOK (aluBody (.threeReg op a b d)) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))))
    {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (a b d : PVM.RegIdx) (hins : c.ins = .threeReg op a b d)
    (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hci : c.i = i := hctx.1
  have hcl : c.layout = L := hctx.2.1
  have hdec : P.decode i = some (.threeReg op a b d) := hins ▸ hctx.2.2.1
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_threeReg P i _ a b d hdec
  have hemit : emitAlu c = aluBody (.threeReg op a b d) ++
      gotoFrom (L.entryL i + BitVec.ofNat 64 (4 * (aluBody (.threeReg op a b d)).length))
        c.contAddr := by
    simp only [emitAlu, hins, hci, hcl]
  rw [hemit] at hasm hexit
  exact alu_template hctx hterm (hne a b d) (Spec.Pvm.freeStep_threeReg P i φ μ op a b d hdec)
    (hbody a b d φ) hasm hat hexit

/-! ## Rows -/

section rows
variable (a b d : PVM.RegIdx) (φ : PVM.Regs)

theorem body_add64 : BodyOK (aluBody (.threeReg .add64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .add64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) := bodyOK_one fun s hregs => by
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [Spec.Pvm.row_add64_bv, ← ha, ← hb, exec_addReg s _ _ _ (regMap_ne_31 d) (regMap_ne_31 a)
    (regMap_ne_31 b)]
  exact regWrite_regStep _ _ _

theorem body_sub64 : BodyOK (aluBody (.threeReg .sub64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .sub64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) := bodyOK_one fun s hregs => by
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [Spec.Pvm.row_sub64_bv, ← ha, ← hb]
  exact exec_subReg s _ _ _ (regMap_ne_31 d) (regMap_ne_31 a) (regMap_ne_31 b)

theorem body_mul64 : BodyOK (aluBody (.threeReg .mul64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .mul64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) := bodyOK_one fun s hregs => by
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  have h := exec_madd s (regMap d) (regMap a) (regMap b) xzr (regMap_ne_31 d) (regMap_ne_31 a)
    (regMap_ne_31 b)
  have hz : read_gpr_zr 64 xzr s = 0#64 := by simp [read_gpr_zr, xzr]
  rw [hz, BitVec.zero_add, ha, hb, ← Spec.Pvm.row_mul64_bv] at h
  exact h

theorem body_log (op : PVM.ThreeRegOp) (opc : BitVec 2) (N : BitVec 1)
    (hopc : opc = 0#2 ∨ opc = 1#2 ∨ opc = 2#2) (hN : N = 0#1 ∨ N = 1#1)
    (hbody : aluBody (.threeReg op a b d) = [logReg opc N (regMap d) (regMap a) (regMap b)])
    (hrow : ∀ x y z : UInt64,
      (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec =
        (DPR.exec_logical_shifted_reg_op (DPR.decode_op opc N) x.toBitVec y.toBitVec).1) :
    BodyOK (aluBody (.threeReg op a b d)) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  rw [hbody]
  refine bodyOK_one fun s hregs => ?_
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [hrow, ← ha, ← hb]
  exact exec_logReg s opc N _ _ _ (regMap_ne_31 d) (regMap_ne_31 a) (regMap_ne_31 b) hopc hN

theorem body_and : BodyOK (aluBody (.threeReg .and a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .and (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_log a b d φ .and 0 0 (by decide) (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_and_bv]; rfl

theorem body_andInv : BodyOK (aluBody (.threeReg .andInv a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .andInv (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_log a b d φ .andInv 0 1 (by decide) (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_andInv_bv]; rfl

theorem body_or : BodyOK (aluBody (.threeReg .or a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .or (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_log a b d φ .or 1 0 (by decide) (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_or_bv]; rfl

theorem body_orInv : BodyOK (aluBody (.threeReg .orInv a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .orInv (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_log a b d φ .orInv 1 1 (by decide) (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_orInv_bv]; rfl

theorem body_xor : BodyOK (aluBody (.threeReg .xor a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .xor (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_log a b d φ .xor 2 0 (by decide) (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_xor_bv]; rfl

theorem body_xnor : BodyOK (aluBody (.threeReg .xnor a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .xnor (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_log a b d φ .xnor 2 1 (by decide) (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_xnor_bv]
    show _ = x.toBitVec ^^^ ~~~y.toBitVec
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_not, BitVec.getElem_xor]
    cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> rfl

theorem body_shift (op : PVM.ThreeRegOp) (opcode : BitVec 6)
    (hop : opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨ opcode = 0b001011#6)
    (hbody : aluBody (.threeReg op a b d) = [shiftV opcode (regMap d) (regMap a) (regMap b)])
    (hrow : ∀ x y z : UInt64,
      (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec =
        shift_reg x.toBitVec (decode_shift (opcode.extractLsb' 0 2))
          (BitVec.ofInt 6 (y.toBitVec.toInt % (64 : Nat)))) :
    BodyOK (aluBody (.threeReg op a b d)) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  rw [hbody]
  refine bodyOK_one fun s hregs => ?_
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [hrow, ← ha, ← hb]
  exact exec_shiftV s opcode _ _ _ (regMap_ne_31 d) (regMap_ne_31 a) (regMap_ne_31 b) hop

theorem body_shloL64 : BodyOK (aluBody (.threeReg .shloL64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .shloL64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shift a b d φ .shloL64 _ (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_shloL64_bv]
    simp only [decode_shift, shift_reg, amount_toNat]
    rfl

theorem body_shloR64 : BodyOK (aluBody (.threeReg .shloR64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .shloR64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shift a b d φ .shloR64 _ (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_shloR64_bv]
    simp only [decode_shift, shift_reg, amount_toNat]
    rfl

theorem body_rotR64 : BodyOK (aluBody (.threeReg .rotR64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .rotR64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shift a b d φ .rotR64 _ (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_rotR64_bv]
    simp only [decode_shift, shift_reg, amount_toNat]
    rfl

end rows

/-- The three-register rows covered so far. -/
def threeRegCovered : List PVM.ThreeRegOp :=
  [.add64, .sub64, .mul64, .and, .andInv, .or, .orInv, .xor, .xnor, .shloL64, .shloR64, .rotR64]

/-- The rows covered so far. -/
def AluRows (ins : PVM.Instr) : Prop :=
  ∃ op a b d, op ∈ threeRegCovered ∧ ins = .threeReg op a b d

/-- **The ALU group's template theorem** (rows so far). For every backend, every context the
    compiler can produce for a covered ALU row, and every state representing (ı, ϱ, ⊤, φ, μ)
    with `emitAlu c` at `entryL i`: within a segment, the model reaches `InstrPost`.

    `hexit` (the template's addresses are not the return address) is the open interface point
    (A) reported to @parent; it is discharged by the layout once the interface carries it. -/
theorem alu_rows_template {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (hrows : AluRows c.ins) (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState}
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  obtain ⟨op, a, b, d, hop, hins⟩ := hrows
  simp only [threeRegCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
  have go := fun hne hbody => threeReg_template op hne hbody a b d hins hctx hasm hat hexit
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact go (fun _ _ _ => by simp [aluBody]) body_add64
  · exact go (fun _ _ _ => by simp [aluBody]) body_sub64
  · exact go (fun _ _ _ => by simp [aluBody]) body_mul64
  · exact go (fun _ _ _ => by simp [aluBody]) body_and
  · exact go (fun _ _ _ => by simp [aluBody]) body_andInv
  · exact go (fun _ _ _ => by simp [aluBody]) body_or
  · exact go (fun _ _ _ => by simp [aluBody]) body_orInv
  · exact go (fun _ _ _ => by simp [aluBody]) body_xor
  · exact go (fun _ _ _ => by simp [aluBody]) body_xnor
  · exact go (fun _ _ _ => by simp [aluBody]) body_shloL64
  · exact go (fun _ _ _ => by simp [aluBody]) body_shloR64
  · exact go (fun _ _ _ => by simp [aluBody]) body_rotR64

end Recomp.Arm64
