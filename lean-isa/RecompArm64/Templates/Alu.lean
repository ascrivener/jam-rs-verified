import RecompArm64.Insts
import Spec.Recomp.AluBv

/-!
# ARM64 ALU templates (group 2a)

Assembly-level templates for jam-lean's `threeRegAlu`, `twoRegImmAlu` and `twoRegAlu` rows, and
their template lemmas. jam-lean is used only through `Spec` (`Spec/Recomp/AluBv.lean`).
-/

namespace Recomp.Arm64

open RecompilerCore

/-! ## Instruction builders (LNSym's decoded forms) -/

/-- The sign-extension tail: `MOVZ X14, #32; LSLV X13, X13, X14` then `ASRV Xd, X13, X14`. -/
def sext32Tail (d : BitVec 5) : List ArmInst × ArmInst :=
  ([movz scratch1 0 32#16, shiftV 0b001000#6 scratch0 scratch0 scratch1],
    shiftV 0b001010#6 d scratch0 scratch1)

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
  | .threeReg .sharR64 a b d => [shiftV 0b001010#6 (regMap d) (regMap a) (regMap b)]
  | .threeReg .add32 a b d =>
    (addReg scratch0 (regMap a) (regMap b) :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]
  | .threeReg .sub32 a b d =>
    (subReg scratch0 (regMap a) (regMap b) :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]
  | .threeReg .mul32 a b d =>
    (madd scratch0 (regMap a) (regMap b) xzr :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]
  | .threeReg .shloL32 a b d => (shiftVW 0b001000#6 scratch0 (regMap a) (regMap b) ::
    (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]
  | .threeReg .shloR32 a b d => (shiftVW 0b001001#6 scratch0 (regMap a) (regMap b) ::
    (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]
  | .threeReg .rotR32 a b d => (shiftVW 0b001011#6 scratch0 (regMap a) (regMap b) ::
    (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]
  | .threeReg .divU64 a b d => [divReg false scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
    [csinv (regMap d) scratch0 xzr 0b0001#4]
  | .threeReg .divS64 a b d => [divReg true scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
    [csinv (regMap d) scratch0 xzr 0b0001#4]
  | .threeReg .remU64 a b d => [divReg false scratch0 (regMap a) (regMap b)] ++
    [msub (regMap d) scratch0 (regMap b) (regMap a)]
  | .threeReg .remS64 a b d => [divReg true scratch0 (regMap a) (regMap b)] ++
    [msub (regMap d) scratch0 (regMap b) (regMap a)]
  | .threeReg .rotL64 a b d =>
    [subReg scratch0 xzr (regMap b)] ++ [shiftV 0b001011#6 (regMap d) (regMap a) scratch0]
  | .threeReg .cmovIz a b d => [cmpReg (regMap b) xzr] ++ [csel (regMap d) (regMap a) (regMap d) 0b0000#4]
  | .threeReg .cmovNz a b d => [cmpReg (regMap b) xzr] ++ [csel (regMap d) (regMap a) (regMap d) 0b0001#4]
  | .threeReg .setLtU a b d =>
    [cmpReg (regMap a) (regMap b), movz scratch0 0 1#16] ++ [csel (regMap d) scratch0 xzr 0b0011#4]
  | .threeReg .setLtS a b d =>
    [cmpReg (regMap a) (regMap b), movz scratch0 0 1#16] ++ [csel (regMap d) scratch0 xzr 0b1011#4]
  | .threeReg .maxU a b d => [cmpReg (regMap a) (regMap b)] ++ [csel (regMap d) (regMap a) (regMap b) 0b0010#4]
  | .threeReg .minU a b d => [cmpReg (regMap a) (regMap b)] ++ [csel (regMap d) (regMap a) (regMap b) 0b0011#4]
  | .threeReg .max a b d => [cmpReg (regMap a) (regMap b)] ++ [csel (regMap d) (regMap a) (regMap b) 0b1010#4]
  | .threeReg .min a b d => [cmpReg (regMap a) (regMap b)] ++ [csel (regMap d) (regMap a) (regMap b) 0b1011#4]
  | .twoReg .moveReg d a => [logReg 1 0 (regMap d) xzr (regMap a)]
  | .twoReg .zeroExtend16 d a => [movz scratch0 0 0xFFFF#16] ++ [logReg 0 0 (regMap d) (regMap a) scratch0]
  | .twoReg .signExtend8 d a => [movz scratch1 0 56#16, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
    [shiftV 0b001010#6 (regMap d) scratch0 scratch1]
  | .twoReg .signExtend16 d a => [movz scratch1 0 48#16, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
    [shiftV 0b001010#6 (regMap d) scratch0 scratch1]
  | _ => []

/-- The ALU template: the body, then continue at `contAddr`. -/
def emitAlu (c : Ctx) : List ArmInst := aluBody c.ins

/-! ## The generic ALU template theorem

Every ALU row's template is a straight-line body that writes only `X0`–`X15`. `alu_template` is
stated with a `gotoFrom` tail for an arbitrary continuation; under the layout's contiguity fact
(`hcont`) the tail is empty, and `emitAlu` is the body alone.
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
  simp only [Isa.readWord, h.2.1]

theorem memRel_frame {L : Layout} {s s' : ArmState} {μ : PVM.Memory} (h : Frame s s')
    (hm : MemRel target L s μ) : MemRel target L s' μ :=
  ⟨fun a ha => (readByte_frame h _).trans (hm.1 a ha),
    fun k hk => (readByte_frame h _).trans (hm.2 k hk)⟩

/-- `Fixed` survives a frame that keeps the three base registers. -/
theorem fixed_frame {L : Layout} {s s' : ArmState} (h : Frame s s')
    (hb : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 23 → read_gpr 64 r s' = read_gpr 64 r s)
    (hf : Fixed target L s) : Fixed target L s' := by
  obtain ⟨hc, hd, h1, h2, h3, h4, hcfg⟩ := hf
  refine ⟨CodeAt.of_frame h hc, fun k hk => (readWord_frame h _).trans (hd k hk), ?_, ?_, ?_, ?_,
    ?_⟩
  · exact (hb memBaseReg (by decide) (by decide)).trans h1
  · exact (hb permBaseReg (by decide) (by decide)).trans h2
  · exact (hb djumpBaseReg (by decide) (by decide)).trans h3
  · exact (hb ctxBaseReg (by decide) (by decide)).trans h4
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
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2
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

/-- Registers outside the scratch range X13–X15 are kept. -/
def KeepsNonScratch (s s' : ArmState) : Prop :=
  ∀ q : BitVec 5, (q.toNat < 13 ∨ 16 ≤ q.toNat) → read_gpr 64 q s' = read_gpr 64 q s

/-- A body `pre ++ [x]`: `pre` runs straight, keeping every non-scratch register, and the last
    instruction writes φ_d's register. -/
theorem bodyOK_seq (pre : List ArmInst) (x : ArmInst) {φ : PVM.Regs} {d : PVM.RegIdx} {u : UInt64}
    (h : ∀ s a, AsmAt s a (pre ++ [x]) → read_pc s = a → read_err s = StateError.None →
      RegsRel target s φ →
      Straight s a pre.length (target.isa.run pre.length s) ∧
      read_pc (target.isa.run pre.length s) = a + BitVec.ofNat 64 (4 * pre.length) ∧
      KeepsNonScratch s (target.isa.run pre.length s) ∧
      RegWrite (target.isa.run pre.length s) (exec_inst x (target.isa.run pre.length s)) (regMap d)
        u.toBitVec) :
    BodyOK (pre ++ [x]) φ (φ.set d u) := by
  intro s a hasm hpc herr hregs
  obtain ⟨S, P, K, F, Pw, G⟩ := h s a hasm hpc herr hregs
  have hs : stepi (target.isa.run pre.length s) = exec_inst x (target.isa.run pre.length s) := by
    have := S.next hasm (by simp) herr P
    simpa using this
  rw [← hs] at F Pw G
  have hrun : target.isa.run (pre ++ [x]).length s = stepi (target.isa.run pre.length s) := by
    rw [List.length_append, List.length_singleton, run_add]; rfl
  rw [hrun]
  refine ⟨?_, ?_, fun k => ?_, fun r hr => ?_⟩
  · have := S.snoc P F
    simpa [run_add, run_one] using this
  · rw [Pw, P, pc4]; simp
  · show read_gpr 64 (regMap k) _ = _
    rw [G, Spec.Pvm.regs_get_set]
    by_cases hk : k = d
    · subst hk; simp
    · rw [if_neg (fun e => hk (regMap_injective e)), if_neg hk, K _ (.inl (regMap_lt k))]
      exact hregs k
  · rw [G, if_neg (regMap_ne_of_ge (by omega) |> fun h e => h e.symm), K _ (.inr hr)]

/-- One flag-setting step at the head of a body. -/
theorem straight_one {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    {p : PState} (hx : FlagWrite s (exec_inst x s) p) :
    Straight s a 1 (target.isa.run 1 s) ∧
      read_pc (target.isa.run 1 s) = a + BitVec.ofNat 64 (4 * 1) ∧
      KeepsNonScratch s (target.isa.run 1 s) ∧ FlagWrite s (target.isa.run 1 s) p := by
  have hs : target.isa.run 1 s = exec_inst x s := step_asm hasm hpc herr
  rw [hs]
  refine ⟨?_, ?_, fun q _ => hx.2.2.1 q, hx⟩
  · have := (Straight.zero hpc).snoc (by simp [hpc]) (step_asm hasm hpc herr ▸ hx.1)
    simpa [run_one, step_asm hasm hpc herr] using this
  · rw [hx.2.1, hpc]

/-- A register write to a scratch register at the head of a body. -/
theorem straight_one_scratch {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 16) {v : BitVec 64}
    (hx : RegWrite s (exec_inst x s) r v) :
    Straight s a 1 (target.isa.run 1 s) ∧
      read_pc (target.isa.run 1 s) = a + BitVec.ofNat 64 (4 * 1) ∧
      KeepsNonScratch s (target.isa.run 1 s) ∧ read_gpr 64 r (target.isa.run 1 s) = v := by
  have hs : target.isa.run 1 s = exec_inst x s := step_asm hasm hpc herr
  rw [hs]
  refine ⟨?_, ?_, fun q hq => ?_, ?_⟩
  · have := (Straight.zero hpc).snoc (by simp [hpc]) (step_asm hasm hpc herr ▸ hx.1)
    simpa [run_one, step_asm hasm hpc herr] using this
  · rw [hx.2.1, hpc]
  · rw [hx.2.2, if_neg (fun e => by subst e; omega)]
  · rw [hx.2.2, if_pos rfl]

/-- A scratch-register write extends a straight run that keeps non-scratch registers. -/
theorem Straight.scratch {s s' : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Straight s a m s') (hasm : AsmAt s a xs) (hm : m < xs.length)
    (herr : read_err s = StateError.None) (hpc : read_pc s' = a + BitVec.ofNat 64 (4 * m))
    (hk : KeepsNonScratch s s') {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 16) {v : BitVec 64}
    (hx : RegWrite s' (exec_inst xs[m] s') r v) :
    Straight s a (m + 1) (stepi s') ∧ read_pc (stepi s') = a + BitVec.ofNat 64 (4 * (m + 1)) ∧
      KeepsNonScratch s (stepi s') ∧ read_gpr 64 r (stepi s') = v ∧
      ∀ q, q ≠ r → read_gpr 64 q (stepi s') = read_gpr 64 q s' := by
  have hs := h.next hasm hm herr hpc
  rw [← hs] at hx
  refine ⟨h.snoc hpc hx.1, by rw [hx.2.1, hpc, pc4], fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rw [hx.2.2, if_neg (fun e => by subst e; omega), hk q hq]
  · rw [hx.2.2, if_pos rfl]
  · rw [hx.2.2, if_neg hq]

/-- A 32-bit row: `x1` computes a value into X13 from φ; the tail sign-extends its low 32 bits
    into φ_d's register. -/
theorem body_sext32 {x1 : ArmInst} {φ : PVM.Regs} {d : PVM.RegIdx} {u : UInt64} {v : BitVec 64}
    (hx1 : ∀ s, RegsRel target s φ → RegWrite s (exec_inst x1 s) scratch0 v)
    (hrow : BitVec.signExtend 64 (v.setWidth 32) = u.toBitVec) :
    BodyOK ((x1 :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]) φ (φ.set d u) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  obtain ⟨S1, P1, K1, G1⟩ := straight_one_scratch hasm hpc herr (by decide) (hx1 s hregs)
  have h1 : (1 : Nat) < ((x1 :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]).length := by
    simp [sext32Tail]
  have h2 : (2 : Nat) < ((x1 :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]).length := by
    simp [sext32Tail]
  have i1 : ((x1 :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2])[1]'h1 =
      movz scratch1 0 32#16 := rfl
  have i2 : ((x1 :: (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2])[2]'h2 =
      shiftV 0b001000#6 scratch0 scratch0 scratch1 := rfl
  obtain ⟨S2, P2, K2, G2, O2⟩ := S1.scratch hasm h1 herr P1 K1 (r := scratch1) (by decide)
    (i1 ▸ exec_movz_32 (target.isa.run 1 s))
  have hw3 := exec_shiftV (stepi (target.isa.run 1 s)) 0b001000#6 scratch0 scratch0 scratch1
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S3, P3, K3, G3, O3⟩ := S2.scratch hasm h2 herr P2 K2 (r := scratch0) (by decide)
    (i2 ▸ hw3)
  have hrun : target.isa.run (x1 :: (sext32Tail (regMap d)).1).length s =
      stepi (stepi (target.isa.run 1 s)) := by
    simp only [sext32Tail, List.length_cons, List.length_nil]
    show target.isa.run (1 + 1 + 1) s = _
    rw [run_add, run_add]; rfl
  rw [hrun]
  refine ⟨S3, P3, K3, ?_⟩
  have hw := exec_shiftV (stepi (stepi (target.isa.run 1 s))) 0b001010#6 (regMap d) scratch0 scratch1
    (regMap_ne_31 d) (by decide) (by decide) (by decide)
  have g14 : read_gpr 64 scratch1 (stepi (stepi (target.isa.run 1 s))) = 32#64 := by
    rw [O3 _ (by decide), G2]
  rw [G3, g14, O2 _ (by decide), G1] at hw
  simp only [decode_shift, shift_reg, amount_toNat] at hw
  have e1 : BitVec.extractLsb' 0 2 (0b001010#6) = 0b10#2 := by decide
  have e2 : BitVec.extractLsb' 0 2 (0b001000#6) = 0b00#2 := by decide
  simp only [e1, e2, show (32#64).toNat % 64 = 32 by decide] at hw
  rw [G2] at hw
  simp only [show (32#64).toNat % 64 = 32 by decide] at hw
  rw [← hrow, ← sext_via_shifts]
  exact hw

/-- A flag-setting step extends a straight run that keeps non-scratch registers. -/
theorem Straight.flag {s s' : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Straight s a m s') (hasm : AsmAt s a xs) (hm : m < xs.length)
    (herr : read_err s = StateError.None) (hpc : read_pc s' = a + BitVec.ofNat 64 (4 * m))
    {p : PState} (hx : FlagWrite s' (exec_inst xs[m] s') p) :
    Straight s a (m + 1) (stepi s') ∧ read_pc (stepi s') = a + BitVec.ofNat 64 (4 * (m + 1)) ∧
      (∀ q, read_gpr 64 q (stepi s') = read_gpr 64 q s') ∧ FlagWrite s' (stepi s') p := by
  have hs := h.next hasm hm herr hpc
  rw [← hs] at hx
  exact ⟨h.snoc hpc hx.1, by rw [hx.2.1, hpc, pc4], hx.2.2.1, hx⟩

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
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hcont : c.term = false →
      c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitAlu c).length)) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hci : c.i = i := hctx.1
  have hcl : c.layout = L := hctx.2.1
  have hdec : P.decode i = some (.threeReg op a b d) := hins ▸ hctx.2.2.1
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_threeReg P i _ a b d hdec
  have hemit : emitAlu c = aluBody (.threeReg op a b d) ++
      gotoFrom (L.entryL i + BitVec.ofNat 64 (4 * (aluBody (.threeReg op a b d)).length))
        c.contAddr := by
    have hc := hcont hterm
    simp only [emitAlu, hins] at hc ⊢
    rw [hc]; simp [gotoFrom]
  rw [hemit] at hasm hexit
  exact alu_template hctx hterm (hne a b d) (Spec.Pvm.freeStep_threeReg P i φ μ op a b d hdec)
    (hbody a b d φ) hasm hat hexit

/-- The template theorem for every two-register row whose body meets `BodyOK`. -/
theorem twoReg_template (op : PVM.TwoRegOp)
    (hne : ∀ d a, aluBody (.twoReg op d a) ≠ [])
    (hbody : ∀ d a φ, BodyOK (aluBody (.twoReg op d a)) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.twoRegAlu op (φ.get a).toNat))))
    {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (d a : PVM.RegIdx) (hins : c.ins = .twoReg op d a)
    (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hcont : c.term = false →
      c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitAlu c).length)) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hdec : P.decode i = some (.twoReg op d a) := hins ▸ hctx.2.2.1
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_twoReg P i _ d a hdec
  have hemit : emitAlu c = aluBody (.twoReg op d a) ++
      gotoFrom (L.entryL i + BitVec.ofNat 64 (4 * (aluBody (.twoReg op d a)).length))
        c.contAddr := by
    have hc := hcont hterm
    simp only [emitAlu, hins] at hc ⊢
    rw [hc]; simp [gotoFrom]
  rw [hemit] at hasm hexit
  exact alu_template hctx hterm (hne d a) (Spec.Pvm.freeStep_twoReg P i φ μ op d a hdec)
    (hbody d a φ) hasm hat hexit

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

theorem body_cmov (op : PVM.ThreeRegOp) (cond : BitVec 4)
    (hval : ∀ (s : ArmState) (x y z : UInt64),
      read_flag .Z s = (if y.toBitVec = 0#64 then 1#1 else 0#1) →
      (if ConditionHolds cond s then x.toBitVec else z.toBitVec) =
        (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec) :
    BodyOK ([cmpReg (regMap b) xzr] ++ [csel (regMap d) (regMap a) (regMap d) cond]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  obtain ⟨S, P, K, F⟩ := straight_one hasm hpc herr (exec_cmpZero s (regMap b) (regMap_ne_31 b))
  refine ⟨S, P, K, ?_⟩
  have hw := exec_csel (target.isa.run 1 s) (regMap d) (regMap a) (regMap d) cond (regMap_ne_31 d)
  simp only [read_gpr_zr, regMap_ne_31, ne_eq, not_false_eq_true, ite_true] at hw
  rw [K _ (.inl (regMap_lt a)), K _ (.inl (regMap_lt d))] at hw
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  have hd : read_gpr 64 (regMap d) s = (φ.get d).toBitVec := hregs d
  rw [ha, hd] at hw
  have hv := hval (target.isa.run 1 s) (φ.get a) (φ.get b) (φ.get d)
    (by rw [F.2.2.2.2.1, cmp_z, hb])
  simp only [hv] at hw
  exact hw

theorem body_cmovIz :
    BodyOK ([cmpReg (regMap b) xzr] ++ [csel (regMap d) (regMap a) (regMap d) 0b0000#4]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .cmovIz (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) :=
  body_cmov a b d φ .cmovIz _ fun s x y z hZ => by
    rw [cond_eq, hZ, Spec.Pvm.row_cmovIz_bv]
    by_cases h : y.toBitVec = 0#64 <;> simp [h]

theorem body_cmovNz :
    BodyOK ([cmpReg (regMap b) xzr] ++ [csel (regMap d) (regMap a) (regMap d) 0b0001#4]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .cmovNz (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) :=
  body_cmov a b d φ .cmovNz _ fun s x y z hZ => by
    rw [cond_ne, hZ, Spec.Pvm.row_cmovNz_bv]
    by_cases h : y.toBitVec = 0#64 <;> simp [h]

theorem body_cmpsel (op : PVM.ThreeRegOp) (cond : BitVec 4)
    (hval : ∀ (s : ArmState) (x y z : UInt64), CmpFlags s x.toBitVec y.toBitVec →
      (if ConditionHolds cond s then x.toBitVec else y.toBitVec) =
        (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec) :
    BodyOK ([cmpReg (regMap a) (regMap b)] ++ [csel (regMap d) (regMap a) (regMap b) cond]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  obtain ⟨S, P, K, F⟩ := straight_one hasm hpc herr
    (exec_cmpReg s (regMap a) (regMap b) (regMap_ne_31 a) (regMap_ne_31 b))
  refine ⟨S, P, K, ?_⟩
  have hw := exec_csel (target.isa.run 1 s) (regMap d) (regMap a) (regMap b) cond (regMap_ne_31 d)
  simp only [read_gpr_zr, regMap_ne_31, ne_eq, not_false_eq_true, ite_true] at hw
  rw [K _ (.inl (regMap_lt a)), K _ (.inl (regMap_lt b))] at hw
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  have hf : CmpFlags (target.isa.run 1 s) (φ.get a).toBitVec (φ.get b).toBitVec := by
    rw [← ha, ← hb]; exact ⟨F.2.2.2.1, F.2.2.2.2.1, F.2.2.2.2.2.1, F.2.2.2.2.2.2⟩
  rw [ha, hb] at hw
  have hv := hval (target.isa.run 1 s) (φ.get a) (φ.get b) (φ.get d) hf
  simp only [hv] at hw
  exact hw

theorem body_maxU : BodyOK ([cmpReg (regMap a) (regMap b)] ++
    [csel (regMap d) (regMap a) (regMap b) 0b0010#4]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .maxU (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_cmpsel a b d φ .maxU _ fun s x y z hf => by
    rw [cond_cs, cmpFlags_ult hf, Spec.Pvm.row_maxU_bv]; by_cases h : x.toBitVec.ult y.toBitVec <;> simp [h]

theorem body_minU : BodyOK ([cmpReg (regMap a) (regMap b)] ++
    [csel (regMap d) (regMap a) (regMap b) 0b0011#4]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .minU (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_cmpsel a b d φ .minU _ fun s x y z hf => by
    rw [cond_cc, cmpFlags_ult hf, Spec.Pvm.row_minU_bv]; by_cases h : x.toBitVec.ult y.toBitVec <;> simp [h]

theorem body_max : BodyOK ([cmpReg (regMap a) (regMap b)] ++
    [csel (regMap d) (regMap a) (regMap b) 0b1010#4]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .max (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_cmpsel a b d φ .max _ fun s x y z hf => by
    rw [cond_ge, cmpFlags_slt hf, Spec.Pvm.row_max_bv]; by_cases h : x.toBitVec.slt y.toBitVec <;> simp [h]

theorem body_min : BodyOK ([cmpReg (regMap a) (regMap b)] ++
    [csel (regMap d) (regMap a) (regMap b) 0b1011#4]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .min (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_cmpsel a b d φ .min _ fun s x y z hf => by
    rw [cond_lt, cmpFlags_slt hf, Spec.Pvm.row_min_bv]; by_cases h : x.toBitVec.slt y.toBitVec <;> simp [h]

/-- `CMP Xa, Xb; MOVZ X13, #1; CSEL Xd, X13, XZR, cond`: φ_d := 1 if `cond` holds after the
    compare, else 0. -/
theorem body_setcc (op : PVM.ThreeRegOp) (cond : BitVec 4)
    (hval : ∀ (s : ArmState) (x y z : UInt64), CmpFlags s x.toBitVec y.toBitVec →
      (if ConditionHolds cond s then 1#64 else 0#64) =
        (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec) :
    BodyOK ([cmpReg (regMap a) (regMap b), movz scratch0 0 1#16] ++
        [csel (regMap d) scratch0 xzr cond]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  obtain ⟨S1, P1, K1, F1⟩ := straight_one hasm hpc herr
    (exec_cmpReg s (regMap a) (regMap b) (regMap_ne_31 a) (regMap_ne_31 b))
  have e2 : stepi (target.isa.run 1 s) = exec_inst (movz scratch0 0 1#16) (target.isa.run 1 s) := by
    have := S1.next hasm (by simp) herr P1; simpa using this
  obtain ⟨F2, P2, G2⟩ := exec_movz_one (target.isa.run 1 s)
  rw [← e2] at F2 P2 G2
  have hrun2 : target.isa.run 2 s = stepi (target.isa.run 1 s) := by
    show target.isa.run (1 + 1) s = _; rw [run_add]; rfl
  have hfl : ∀ f, read_flag f (target.isa.run 2 s) = read_flag f (target.isa.run 1 s) := by
    intro f; rw [hrun2, e2]; exact flag_movz _ scratch0 (by decide) 0 1#16 f
  refine ⟨?_, ?_, fun q hq => ?_, ?_⟩
  · have := S1.snoc P1 F2; simpa [hrun2] using this
  · show read_pc (target.isa.run 2 s) = _
    rw [hrun2, P2, P1, pc4]; rfl
  · show read_gpr 64 q (target.isa.run 2 s) = _
    rw [hrun2, G2, if_neg (fun e => by subst e; simp [scratch0] at hq), K1 q hq]
  · show RegWrite (target.isa.run 2 s) _ _ _
    have hw := exec_csel (target.isa.run 2 s) (regMap d) scratch0 xzr cond (regMap_ne_31 d)
    have h13 : read_gpr_zr 64 scratch0 (target.isa.run 2 s) = 1#64 := by
      simp only [read_gpr_zr, show scratch0 ≠ 31#5 by decide, ne_eq, not_false_eq_true, ite_true]
      rw [hrun2, G2, if_pos rfl]
    have hz : read_gpr_zr 64 xzr (target.isa.run 2 s) = 0#64 := by simp [read_gpr_zr, xzr]
    have hf : CmpFlags (target.isa.run 2 s) (φ.get a).toBitVec (φ.get b).toBitVec := by
      unfold CmpFlags
      rw [hfl, hfl, hfl, hfl, ← ha, ← hb]
      exact ⟨F1.2.2.2.1, F1.2.2.2.2.1, F1.2.2.2.2.2.1, F1.2.2.2.2.2.2⟩
    rw [h13, hz, hval _ (φ.get a) (φ.get b) (φ.get d) hf] at hw
    exact hw

theorem body_setLtU :
    BodyOK ([cmpReg (regMap a) (regMap b), movz scratch0 0 1#16] ++
        [csel (regMap d) scratch0 xzr 0b0011#4]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .setLtU (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) :=
  body_setcc a b d φ .setLtU _ fun s x y z hf => by
    rw [cond_cc, cmpFlags_ult hf, Spec.Pvm.row_setLtU_bv]
    by_cases h : x.toBitVec.ult y.toBitVec <;> simp [h]

theorem body_setLtS :
    BodyOK ([cmpReg (regMap a) (regMap b), movz scratch0 0 1#16] ++
        [csel (regMap d) scratch0 xzr 0b1011#4]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .setLtS (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) :=
  body_setcc a b d φ .setLtS _ fun s x y z hf => by
    rw [cond_lt, cmpFlags_slt hf, Spec.Pvm.row_setLtS_bv]
    by_cases h : x.toBitVec.slt y.toBitVec <;> simp [h]

theorem body_sharR64 : BodyOK (aluBody (.threeReg .sharR64 a b d)) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .sharR64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shift a b d φ .sharR64 _ (by decide) rfl fun x y z => by
    rw [Spec.Pvm.row_sharR64_bv]
    simp only [decode_shift, shift_reg, amount_toNat]
    rfl

theorem body_rotL64 : BodyOK ([subReg scratch0 xzr (regMap b)] ++
    [shiftV 0b001011#6 (regMap d) (regMap a) scratch0]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .rotL64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  obtain ⟨S, P, K, G⟩ := straight_one_scratch hasm hpc herr (by decide)
    (exec_negReg s scratch0 (regMap b) (by decide) (regMap_ne_31 b))
  refine ⟨S, P, K, ?_⟩
  have hw := exec_shiftV (target.isa.run 1 s) 0b001011#6 (regMap d) (regMap a) scratch0
    (regMap_ne_31 d) (regMap_ne_31 a) (by decide) (by decide)
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [G, K _ (.inl (regMap_lt a)), ha, hb] at hw
  simp only [decode_shift, shift_reg, amount_toNat] at hw
  have e : BitVec.extractLsb' 0 2 (0b001011#6) = 0b11#2 := by decide
  rw [Spec.Pvm.row_rotL64_bv, show (φ.get b).toNat = (φ.get b).toBitVec.toNat from rfl,
    ← rotateRight_neg]
  simpa [e] using hw

theorem body_add32 : BodyOK ((addReg scratch0 (regMap a) (regMap b) :: (sext32Tail (regMap d)).1) ++
    [(sext32Tail (regMap d)).2]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .add32 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_sext32 (v := (φ.get a).toBitVec + (φ.get b).toBitVec)
    (fun s hregs => by
      have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
      have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      rw [← ha, ← hb, exec_addReg s _ _ _ (by decide) (regMap_ne_31 a) (regMap_ne_31 b)]
      exact regWrite_regStep _ _ _)
    (by rw [Spec.Pvm.row_add32_bv]; congr 1; apply BitVec.eq_of_toNat_eq; simp)

theorem body_sub32 : BodyOK ((subReg scratch0 (regMap a) (regMap b) :: (sext32Tail (regMap d)).1) ++
    [(sext32Tail (regMap d)).2]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .sub32 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_sext32 (v := (φ.get a).toBitVec - (φ.get b).toBitVec)
    (fun s hregs => by
      have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
      have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      rw [← ha, ← hb]; exact exec_subReg s _ _ _ (by decide) (regMap_ne_31 a) (regMap_ne_31 b))
    (by rw [Spec.Pvm.row_sub32_bv]; congr 1; apply BitVec.eq_of_toNat_eq
        have hb : (φ.get b).toNat < 18446744073709551616 := (φ.get b).toNat_lt_size
        simp [BitVec.toNat_sub]; omega)

theorem body_mul32 : BodyOK ((madd scratch0 (regMap a) (regMap b) xzr :: (sext32Tail (regMap d)).1) ++
    [(sext32Tail (regMap d)).2]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .mul32 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_sext32 (v := (φ.get a).toBitVec * (φ.get b).toBitVec)
    (fun s hregs => by
      have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
      have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      have h := exec_madd s scratch0 (regMap a) (regMap b) xzr (by decide) (regMap_ne_31 a)
        (regMap_ne_31 b)
      have hz : read_gpr_zr 64 xzr s = 0#64 := by simp [read_gpr_zr, xzr]
      rw [hz, BitVec.zero_add, ha, hb] at h
      exact h)
    (by rw [Spec.Pvm.row_mul32_bv]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod])

theorem body_shiftW (op : PVM.ThreeRegOp) (opcode : BitVec 6)
    (hop : opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨ opcode = 0b001011#6)
    (hrow : ∀ x y z : UInt64,
      (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec =
        BitVec.signExtend 64 (shift_reg (x.toBitVec.setWidth 32) (decode_shift (opcode.extractLsb' 0 2))
          (BitVec.ofInt 6 ((y.toBitVec.setWidth 32).toInt % (32 : Nat))))) :
    BodyOK ((shiftVW opcode scratch0 (regMap a) (regMap b) :: (sext32Tail (regMap d)).1) ++
      [(sext32Tail (regMap d)).2]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) :=
  body_sext32 (v := BitVec.setWidth 64 (shift_reg ((φ.get a).toBitVec.setWidth 32)
      (decode_shift (opcode.extractLsb' 0 2))
      (BitVec.ofInt 6 (((φ.get b).toBitVec.setWidth 32).toInt % (32 : Nat)))))
    (fun s hregs => by
      have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
      have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      rw [← ha, ← hb]
      exact exec_shiftVW s opcode _ _ _ (by decide) (regMap_ne_31 a) (regMap_ne_31 b) hop)
    (by rw [setWidth_setWidth_32, hrow])

theorem body_shloL32 : BodyOK ((shiftVW 0b001000#6 scratch0 (regMap a) (regMap b) ::
    (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .shloL32 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shiftW a b d φ .shloL32 _ (by decide) fun x y z => by
    rw [Spec.Pvm.row_shloL32_bv]
    simp only [decode_shift, shift_reg, amount32_toNat]
    congr 2; simp

theorem body_shloR32 : BodyOK ((shiftVW 0b001001#6 scratch0 (regMap a) (regMap b) ::
    (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .shloR32 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shiftW a b d φ .shloR32 _ (by decide) fun x y z => by
    rw [Spec.Pvm.row_shloR32_bv]
    simp only [decode_shift, shift_reg, amount32_toNat]
    congr 2; simp

theorem body_rotR32 : BodyOK ((shiftVW 0b001011#6 scratch0 (regMap a) (regMap b) ::
    (sext32Tail (regMap d)).1) ++ [(sext32Tail (regMap d)).2]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .rotR32 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_shiftW a b d φ .rotR32 _ (by decide) fun x y z => by
    rw [Spec.Pvm.row_rotR32_bv]
    simp only [decode_shift, shift_reg, amount32_toNat]
    congr 2; simp

theorem body_rem (sgn : Bool) (op : PVM.ThreeRegOp)
    (hrow : ∀ x y z : UInt64,
      (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec =
        x.toBitVec - (if sgn then x.toBitVec.sdiv y.toBitVec else x.toBitVec.udiv y.toBitVec) *
          y.toBitVec) :
    BodyOK ([divReg sgn scratch0 (regMap a) (regMap b)] ++
        [msub (regMap d) scratch0 (regMap b) (regMap a)]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  obtain ⟨S, P, K, G⟩ := straight_one_scratch hasm hpc herr (by decide)
    (exec_divReg s sgn scratch0 (regMap a) (regMap b) (by decide) (regMap_ne_31 a) (regMap_ne_31 b))
  refine ⟨S, P, K, ?_⟩
  have hw := exec_msub (target.isa.run 1 s) (regMap d) scratch0 (regMap b) (regMap a)
    (regMap_ne_31 d) (by decide) (regMap_ne_31 b) (regMap_ne_31 a)
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  rw [G, K _ (.inl (regMap_lt a)), K _ (.inl (regMap_lt b)), ha, hb] at hw
  rw [hrow]; exact hw

theorem body_remU64 : BodyOK ([divReg false scratch0 (regMap a) (regMap b)] ++
    [msub (regMap d) scratch0 (regMap b) (regMap a)]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .remU64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_rem a b d φ false .remU64 fun x y z => by
    rw [Spec.Pvm.row_remU64_bv]; exact (sub_udiv_mul _ _).symm

theorem body_remS64 : BodyOK ([divReg true scratch0 (regMap a) (regMap b)] ++
    [msub (regMap d) scratch0 (regMap b) (regMap a)]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .remS64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_rem a b d φ true .remS64 fun x y z => by
    rw [Spec.Pvm.row_remS64_bv]; exact (sub_sdiv_mul _ _).symm

theorem body_div (sgn : Bool) (op : PVM.ThreeRegOp)
    (hrow : ∀ x y z : UInt64,
      (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec =
        if y.toBitVec = 0#64 then BitVec.allOnes 64
        else if sgn then x.toBitVec.sdiv y.toBitVec else x.toBitVec.udiv y.toBitVec) :
    BodyOK ([divReg sgn scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
        [csinv (regMap d) scratch0 xzr 0b0001#4]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu op (φ.get a).toNat (φ.get b).toNat
        (φ.get d).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  have hb : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
  obtain ⟨S1, P1, K1, G1⟩ := straight_one_scratch hasm hpc herr (by decide)
    (exec_divReg s sgn scratch0 (regMap a) (regMap b) (by decide) (regMap_ne_31 a) (regMap_ne_31 b))
  have h1 : (1 : Nat) < ([divReg sgn scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
      [csinv (regMap d) scratch0 xzr 0b0001#4]).length := by simp
  have i1 : ([divReg sgn scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
      [csinv (regMap d) scratch0 xzr 0b0001#4])[1]'h1 = cmpReg (regMap b) xzr := rfl
  obtain ⟨S2, P2, R2, F2⟩ := S1.flag hasm h1 herr P1
    (i1 ▸ exec_cmpZero (target.isa.run 1 s) (regMap b) (regMap_ne_31 b))
  have hrun : target.isa.run [divReg sgn scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr].length s =
      stepi (target.isa.run 1 s) := by
    show target.isa.run (1 + 1) s = _; rw [run_add]; rfl
  rw [hrun]
  refine ⟨S2, P2, fun q hq => (R2 q).trans (K1 q hq), ?_⟩
  have hw := exec_csinv (stepi (target.isa.run 1 s)) (regMap d) scratch0 xzr 0b0001#4
    (regMap_ne_31 d)
  have h13 : read_gpr_zr 64 scratch0 (stepi (target.isa.run 1 s)) =
      if sgn then (φ.get a).toBitVec.sdiv (φ.get b).toBitVec
      else (φ.get a).toBitVec.udiv (φ.get b).toBitVec := by
    simp only [read_gpr_zr, show scratch0 ≠ 31#5 by decide, ne_eq, not_false_eq_true, ite_true]
    rw [R2, G1, ha, hb]
  have hz : read_gpr_zr 64 xzr (stepi (target.isa.run 1 s)) = 0#64 := by simp [read_gpr_zr, xzr]
  have hZ : read_flag .Z (stepi (target.isa.run 1 s)) =
      if (φ.get b).toBitVec = 0#64 then 1#1 else 0#1 := by
    rw [F2.2.2.2.2.1, cmp_z, K1 _ (.inl (regMap_lt b)), hb]
  rw [h13, hz, cond_ne, hZ] at hw
  rw [hrow]
  by_cases hb0 : (φ.get b).toBitVec = 0#64
  · simp only [hb0, ite_true] at hw ⊢; simpa using hw
  · simp only [hb0, ite_false] at hw ⊢; simpa using hw

theorem body_divU64 : BodyOK ([divReg false scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
    [csinv (regMap d) scratch0 xzr 0b0001#4]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .divU64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_div a b d φ false .divU64 fun x y z => by rw [Spec.Pvm.row_divU64_bv]; rfl

theorem body_divS64 : BodyOK ([divReg true scratch0 (regMap a) (regMap b), cmpReg (regMap b) xzr] ++
    [csinv (regMap d) scratch0 xzr 0b0001#4]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.threeRegAlu .divS64 (φ.get a).toNat (φ.get b).toNat
      (φ.get d).toNat))) :=
  body_div a b d φ true .divS64 fun x y z => by rw [Spec.Pvm.row_divS64_bv]; rfl

end rows

section rows2
variable (d a : PVM.RegIdx) (φ : PVM.Regs)

theorem body_moveReg : BodyOK [logReg 1 0 (regMap d) xzr (regMap a)] φ
    (φ.set d (UInt64.ofNat (PVM.Exec.twoRegAlu .moveReg (φ.get a).toNat))) :=
  bodyOK_one fun s hregs => by
    have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
    rw [Spec.Pvm.row_moveReg_bv, ← ha]
    exact exec_movReg s _ _ (regMap_ne_31 d) (regMap_ne_31 a)

theorem body_zeroExtend16 : BodyOK ([movz scratch0 0 0xFFFF#16] ++
    [logReg 0 0 (regMap d) (regMap a) scratch0]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.twoRegAlu .zeroExtend16 (φ.get a).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  obtain ⟨S, P, K, G⟩ := straight_one_scratch hasm hpc herr (by decide)
    (exec_movz0 s scratch0 (by decide) 0xFFFF#16)
  refine ⟨S, P, K, ?_⟩
  have hw := exec_logReg (target.isa.run 1 s) 0 0 (regMap d) (regMap a) scratch0 (regMap_ne_31 d)
    (regMap_ne_31 a) (by decide) (by decide) (by decide)
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  rw [G, K _ (.inl (regMap_lt a)), ha] at hw
  rw [Spec.Pvm.row_zeroExtend16_bv]
  simpa [DPR.decode_op, DPR.exec_logical_shifted_reg_op] using hw

/-- `MOVZ X14, #(64−w); LSLV X13, Xa, X14; ASRV Xd, X13, X14`: sign-extend the low `w` bits. -/
theorem body_sextW (op : PVM.TwoRegOp) (w : Nat) (hw0 : 0 < w) (hw64 : w ≤ 64) (k : BitVec 16)
    (hk : k.setWidth 64 = BitVec.ofNat 64 (64 - w))
    (hrow : ∀ x : UInt64, (UInt64.ofNat (PVM.Exec.twoRegAlu op x.toNat)).toBitVec =
      BitVec.signExtend 64 (x.toBitVec.setWidth w)) :
    BodyOK ([movz scratch1 0 k, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
      [shiftV 0b001010#6 (regMap d) scratch0 scratch1]) φ
      (φ.set d (UInt64.ofNat (PVM.Exec.twoRegAlu op (φ.get a).toNat))) := by
  refine bodyOK_seq _ _ fun s a0 hasm hpc herr hregs => ?_
  have ha : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
  obtain ⟨S1, P1, K1, G1⟩ := straight_one_scratch hasm hpc herr (by decide)
    (exec_movz0 s scratch1 (by decide) k)
  have h1 : (1 : Nat) < ([movz scratch1 0 k, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
      [shiftV 0b001010#6 (regMap d) scratch0 scratch1]).length := by simp
  have i1 : ([movz scratch1 0 k, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
      [shiftV 0b001010#6 (regMap d) scratch0 scratch1])[1]'h1 =
      shiftV 0b001000#6 scratch0 (regMap a) scratch1 := rfl
  have hw2 := exec_shiftV (target.isa.run 1 s) 0b001000#6 scratch0 (regMap a) scratch1
    (by decide) (regMap_ne_31 a) (by decide) (by decide)
  obtain ⟨S2, P2, K2, G2, O2⟩ := S1.scratch hasm h1 herr P1 K1 (r := scratch0) (by decide)
    (i1 ▸ hw2)
  have hrun : target.isa.run [movz scratch1 0 k, shiftV 0b001000#6 scratch0 (regMap a) scratch1].length s =
      stepi (target.isa.run 1 s) := by
    show target.isa.run (1 + 1) s = _; rw [run_add]; rfl
  rw [hrun]
  refine ⟨S2, P2, K2, ?_⟩
  have hw := exec_shiftV (stepi (target.isa.run 1 s)) 0b001010#6 (regMap d) scratch0 scratch1
    (regMap_ne_31 d) (by decide) (by decide) (by decide)
  have g14 : read_gpr 64 scratch1 (stepi (target.isa.run 1 s)) = BitVec.ofNat 64 (64 - w) := by
    rw [O2 _ (by decide), G1, hk]
  rw [G2, g14, K1 _ (.inl (regMap_lt a)), G1, hk, ha] at hw
  simp only [decode_shift, shift_reg, amount_toNat] at hw
  have e1 : BitVec.extractLsb' 0 2 (0b001010#6) = 0b10#2 := by decide
  have e2 : BitVec.extractLsb' 0 2 (0b001000#6) = 0b00#2 := by decide
  have e3 : (BitVec.ofNat 64 (64 - w)).toNat % 64 = 64 - w := by
    rw [BitVec.toNat_ofNat]; rcases Nat.lt_or_ge w 64 with h | h
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · have : w = 64 := by omega
      subst this; rfl
  simp only [e1, e2, e3] at hw
  rw [hrow, ← sext_via_shifts_w _ w hw0 hw64]
  exact hw

theorem body_signExtend8 : BodyOK ([movz scratch1 0 56#16, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
    [shiftV 0b001010#6 (regMap d) scratch0 scratch1]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.twoRegAlu .signExtend8 (φ.get a).toNat))) :=
  body_sextW d a φ .signExtend8 8 (by decide) (by decide) 56#16 (by decide)
    Spec.Pvm.row_signExtend8_bv

theorem body_signExtend16 : BodyOK ([movz scratch1 0 48#16, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
    [shiftV 0b001010#6 (regMap d) scratch0 scratch1]) φ
    (φ.set d (UInt64.ofNat (PVM.Exec.twoRegAlu .signExtend16 (φ.get a).toNat))) :=
  body_sextW d a φ .signExtend16 16 (by decide) (by decide) 48#16 (by decide)
    Spec.Pvm.row_signExtend16_bv

end rows2

/-- The three-register rows covered so far. -/
def threeRegCovered : List PVM.ThreeRegOp :=
  [.add64, .sub64, .mul64, .and, .andInv, .or, .orInv, .xor, .xnor, .shloL64, .shloR64, .rotR64,
    .cmovIz, .cmovNz, .setLtU, .setLtS, .maxU, .minU, .max, .min, .sharR64, .rotL64,
    .add32, .sub32, .mul32, .shloL32, .shloR32, .rotR32,
    .divU64, .divS64, .remU64, .remS64]

/-- The two-register rows covered so far. -/
def twoRegCovered : List PVM.TwoRegOp := [.moveReg, .zeroExtend16, .signExtend8, .signExtend16]

/-- The rows covered so far. -/
def AluRows (ins : PVM.Instr) : Prop :=
  (∃ op a b d, op ∈ threeRegCovered ∧ ins = .threeReg op a b d) ∨
  (∃ op d a, op ∈ twoRegCovered ∧ ins = .twoReg op d a)

/-- **The ALU group's template theorem** (rows so far). For every backend, every context the
    compiler can produce for a covered ALU row, and every state representing (ı, ϱ, ⊤, φ, μ)
    with `emitAlu c` at `entryL i`: within a segment, the model reaches `InstrPost`.

    `hexit` (none of the template's addresses is the return address) and `hcont` (a
    non-terminator's successor is laid out right after it) come from the layout:
    `templateOKOn_of_asm` derives them from `TemplateOK`'s hypotheses. -/
theorem alu_rows_template {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (hrows : AluRows c.ins) (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState}
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hcont : c.term = false →
      c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitAlu c).length)) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  rcases hrows with ⟨op, a, b, d, hop, hins⟩ | ⟨op, d, a, hop, hins⟩
  swap
  · simp only [twoRegCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
    have go := fun hne hbody => twoReg_template op hne hbody d a hins hctx hasm hat hexit hcont
    rcases hop with rfl | rfl | rfl | rfl
    · exact go (fun _ _ => by simp [aluBody]) body_moveReg
    · exact go (fun _ _ => by simp [aluBody]) body_zeroExtend16
    · exact go (fun _ _ => by simp [aluBody]) body_signExtend8
    · exact go (fun _ _ => by simp [aluBody]) body_signExtend16
  simp only [threeRegCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
  have go := fun hne hbody => threeReg_template op hne hbody a b d hins hctx hasm hat hexit hcont
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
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
  · exact go (fun _ _ _ => by simp [aluBody]) body_cmovIz
  · exact go (fun _ _ _ => by simp [aluBody]) body_cmovNz
  · exact go (fun _ _ _ => by simp [aluBody]) body_setLtU
  · exact go (fun _ _ _ => by simp [aluBody]) body_setLtS
  · exact go (fun _ _ _ => by simp [aluBody]) body_maxU
  · exact go (fun _ _ _ => by simp [aluBody]) body_minU
  · exact go (fun _ _ _ => by simp [aluBody]) body_max
  · exact go (fun _ _ _ => by simp [aluBody]) body_min
  · exact go (fun _ _ _ => by simp [aluBody]) body_sharR64
  · exact go (fun _ _ _ => by simp [aluBody]) body_rotL64
  · exact go (fun _ _ _ => by simp [aluBody]) body_add32
  · exact go (fun _ _ _ => by simp [aluBody]) body_sub32
  · exact go (fun _ _ _ => by simp [aluBody]) body_mul32
  · exact go (fun _ _ _ => by simp [aluBody]) body_shloL32
  · exact go (fun _ _ _ => by simp [aluBody]) body_shloR32
  · exact go (fun _ _ _ => by simp [aluBody]) body_rotR32
  · exact go (fun _ _ _ => by simp [aluBody]) body_divU64
  · exact go (fun _ _ _ => by simp [aluBody]) body_divS64
  · exact go (fun _ _ _ => by simp [aluBody]) body_remU64
  · exact go (fun _ _ _ => by simp [aluBody]) body_remS64

/-- **The ALU group's assembly-level obligation** for the rows covered so far, for every
    backend. With the encoder theorem, `templateOKOn_of_asm` turns it into `TemplateOKOn`. -/
theorem alu_templateOKAsm (B : Backend) : TemplateOKAsmOn B AluRows emitAlu :=
  fun _ _ _ _ hrows hctx hexit _ _ hcont _ _ _ _ _ hasm _ hat =>
    alu_rows_template hrows hctx hasm hat hexit hcont

end Recomp.Arm64
