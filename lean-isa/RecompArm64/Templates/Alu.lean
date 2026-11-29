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

/-- The three-register rows covered so far. -/
def threeRegCovered : List PVM.ThreeRegOp :=
  [.add64, .sub64, .mul64, .and, .andInv, .or, .orInv, .xor, .xnor, .shloL64, .shloR64, .rotR64,
    .cmovIz, .cmovNz, .setLtU, .setLtS, .maxU, .minU, .max, .min, .sharR64, .rotL64,
    .add32, .sub32, .mul32, .shloL32, .shloR32, .rotR32,
    .divU64, .divS64, .remU64, .remS64, .sharR32]

/-- A source operand: a PVM register (X0–X12) or the immediate register X14. -/
def SrcOK (r : BitVec 5) : Prop := r.toNat < 13 ∨ r = scratch1

theorem SrcOK.ne31 {r : BitVec 5} (h : SrcOK r) : r ≠ 31#5 := by
  rcases h with h | rfl
  · intro e; subst e; simp at h
  · decide
theorem SrcOK.ne13 {r : BitVec 5} (h : SrcOK r) : r ≠ scratch0 := by
  rcases h with h | rfl
  · intro e; subst e; simp [scratch0] at h
  · decide
theorem dst_ne31 {r : BitVec 5} (h : r.toNat < 13) : r ≠ 31#5 := by
  intro e; subst e; simp at h

/-- The opcode of a one-instruction native body (the three-register forms). -/
def nat1 : PVM.ThreeRegOp → Option (BitVec 5 → BitVec 5 → BitVec 5 → ArmInst)
  | .add64 => some fun ra rb rd => addReg rd ra rb
  | .sub64 => some fun ra rb rd => subReg rd ra rb
  | .mul64 => some fun ra rb rd => madd rd ra rb xzr
  | .and => some fun ra rb rd => logReg 0 0 rd ra rb
  | .andInv => some fun ra rb rd => logReg 0 1 rd ra rb
  | .or => some fun ra rb rd => logReg 1 0 rd ra rb
  | .orInv => some fun ra rb rd => logReg 1 1 rd ra rb
  | .xor => some fun ra rb rd => logReg 2 0 rd ra rb
  | .xnor => some fun ra rb rd => logReg 2 1 rd ra rb
  | .shloL64 => some fun ra rb rd => shiftV 0b001000#6 rd ra rb
  | .shloR64 => some fun ra rb rd => shiftV 0b001001#6 rd ra rb
  | .sharR64 => some fun ra rb rd => shiftV 0b001010#6 rd ra rb
  | .rotR64 => some fun ra rb rd => shiftV 0b001011#6 rd ra rb
  | _ => none

/-- The native body of a three-register row, on machine registers. -/
def body3 (op : PVM.ThreeRegOp) (ra rb rd : BitVec 5) : List ArmInst :=
  match nat1 op with
  | some f => [f ra rb rd]
  | none =>
    match op with
    | .rotL64 => [subReg scratch0 xzr rb] ++ [shiftV 0b001011#6 rd ra scratch0]
    | .cmovIz => [cmpReg rb xzr] ++ [csel rd ra rd 0b0000#4]
    | .cmovNz => [cmpReg rb xzr] ++ [csel rd ra rd 0b0001#4]
    | .maxU => [cmpReg ra rb] ++ [csel rd ra rb 0b0010#4]
    | .minU => [cmpReg ra rb] ++ [csel rd ra rb 0b0011#4]
    | .max => [cmpReg ra rb] ++ [csel rd ra rb 0b1010#4]
    | .min => [cmpReg ra rb] ++ [csel rd ra rb 0b1011#4]
    | .setLtU => [cmpReg ra rb, movz scratch0 0 1#16] ++ [csel rd scratch0 xzr 0b0011#4]
    | .setLtS => [cmpReg ra rb, movz scratch0 0 1#16] ++ [csel rd scratch0 xzr 0b1011#4]
    | .add32 => (addReg scratch0 ra rb :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .sub32 => (subReg scratch0 ra rb :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .mul32 => (madd scratch0 ra rb xzr :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .shloL32 => (shiftVW 0b001000#6 scratch0 ra rb :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .shloR32 => (shiftVW 0b001001#6 scratch0 ra rb :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .rotR32 => (shiftVW 0b001011#6 scratch0 ra rb :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .sharR32 => (shiftVW 0b001010#6 scratch0 ra rb :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]
    | .divU64 => [divReg false scratch0 ra rb, cmpReg rb xzr] ++ [csinv rd scratch0 xzr 0b0001#4]
    | .divS64 => [divReg true scratch0 ra rb, cmpReg rb xzr] ++ [csinv rd scratch0 xzr 0b0001#4]
    | .remU64 => [divReg false scratch0 ra rb] ++ [msub rd scratch0 rb ra]
    | .remS64 => [divReg true scratch0 ra rb] ++ [msub rd scratch0 rb ra]
    | _ => []

/-- The template body for one ALU row (without the continuation). Empty for rows not yet
    covered (they are excluded by `AluRows`). -/
def aluBody : PVM.Instr → List ArmInst
  | .threeReg op a b d => body3 op (regMap a) (regMap b) (regMap d)
  | .twoRegImm op a b x =>
    match Spec.Pvm.immMap op with
    | some (op', .bx) => movConst scratch1 x.toBitVec ++ body3 op' (regMap b) scratch1 (regMap a)
    | some (op', _) => movConst scratch1 x.toBitVec ++ body3 op' scratch1 (regMap b) (regMap a)
    | none => []
  | .twoReg .moveReg d a => [logReg 1 0 (regMap d) xzr (regMap a)]
  | .twoReg .zeroExtend16 d a => [movz scratch0 0 0xFFFF#16] ++ [logReg 0 0 (regMap d) (regMap a) scratch0]
  | .twoReg .signExtend8 d a => [movz scratch1 0 56#16, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
    [shiftV 0b001010#6 (regMap d) scratch0 scratch1]
  | .twoReg .signExtend16 d a => [movz scratch1 0 48#16, shiftV 0b001000#6 scratch0 (regMap a) scratch1] ++
    [shiftV 0b001010#6 (regMap d) scratch0 scratch1]
  | .regImm .loadImm a x => movConst (regMap a) x.toBitVec
  | .regExtImm .loadImm64 a x => movConst (regMap a) x.toBitVec
  | _ => []

/-- The ALU template: the body, then continue at `contAddr`. -/
def emitAlu (c : Ctx) : List ArmInst := aluBody c.ins

/-! ## The generic ALU template theorem

Every ALU row's template is a straight-line body that writes only `X0`–`X15`, and the layout puts
the next instruction's template right after it (`TemplateOK`'s contiguity hypothesis), so
`emitAlu` is the body alone: no branch.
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

/-- `Fixed` survives a frame that keeps the base registers and the exit register (X20–X24). -/
theorem fixed_frame {L : Layout} {s s' : ArmState} (h : Frame s s')
    (hb : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 24 → read_gpr 64 r s' = read_gpr 64 r s)
    (hf : Fixed target L s) : Fixed target L s' := by
  obtain ⟨hc, hd, h1, h2, h3, h4, h5, hcfg⟩ := hf
  refine ⟨CodeAt.of_frame h hc, fun k hk => (readWord_frame h _).trans (hd k hk), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact (hb memBaseReg (by decide) (by decide)).trans h1
  · exact (hb permBaseReg (by decide) (by decide)).trans h2
  · exact (hb djumpBaseReg (by decide) (by decide)).trans h3
  · exact (hb ctxBaseReg (by decide) (by decide)).trans h4
  · exact (hb exitReg (by decide) (by decide)).trans h5
  · show read_err s' = _; exact h.2.2.trans hcfg

theorem alu_template {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (hctx : CtxFor L (B.panicStub L) P i c) (hterm : c.term = false)
    {body : List ArmInst} {φ φ' : PVM.Regs} {μ : PVM.Memory} (hne : body ≠ [])
    (hfree : P.freeStep i φ μ = (.cont, P.next i, φ', μ)) (hbody : BodyOK body φ φ')
    {s : ArmState} {gas : UInt64}
    (hasm : AsmAt s (L.entryL i) body)
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < body.length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hnext : c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * body.length)) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  obtain ⟨hfix, hpc, hgas, hregs, hmem⟩ := hat
  obtain ⟨_, _, _, hzeta, hcont, _⟩ := hctx
  have hpc' : read_pc s = L.entryL i := hpc
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2.2
  obtain ⟨S, p1, r1, k1⟩ := hbody s _ hasm hpc' herr hregs
  refine ⟨body.length, List.length_pos_iff.mpr hne, ⟨fun k hk => ?_, fun k hk a ha => ?_⟩, ?_⟩
  · show read_pc _ ≠ _
    rw [(S.2 k (Nat.le_of_lt hk)).2 hk]
    exact hexit k hk
  · exact readByte_frame (S.2 k hk).1 a
  · -- jam-lean's side: ▸ to `next i`, registers φ', memory μ
    have hT : PVM.isTerminator (P.zeta i) = false := hzeta ▸ hterm
    simp only [InstrPost, hfree, hT, Bool.not_false]
    have hF : Frame s (target.isa.run body.length s) := S.frame
    refine ⟨fixed_frame hF (fun r h1 _ => k1 r (by omega)) hfix, ?_, ?_, r1, memRel_frame hF hmem⟩
    · show read_pc _ = _
      rw [p1, ← hnext, hcont, hterm]; rfl
    · show read_gpr 64 gasReg _ = _
      rw [k1 gasReg (by decide)]; exact hgas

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

/-! ## Native bodies: machine-register operands -/


/-- `body` computes `F` of the native registers `ra`, `rb`, `rd` into `rd`: from any error-free
    state at `a0` with `body` at `a0`, it runs straight through to `a0 + 4|body|`, writes
    `F x y z` into `rd` (x, y, z the initial values of ra, rb, rd), and keeps every register other
    than `rd` outside the scratch range X13–X15. -/
def NatOK (body : List ArmInst) (ra rb rd : BitVec 5)
    (F : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ s a0 x y z, AsmAt s a0 body → read_pc s = a0 → read_err s = StateError.None →
    read_gpr 64 ra s = x → read_gpr 64 rb s = y → read_gpr 64 rd s = z →
    Straight s a0 body.length (target.isa.run body.length s) ∧
    read_pc (target.isa.run body.length s) = a0 + BitVec.ofNat 64 (4 * body.length) ∧
    (∀ q : BitVec 5, q ≠ rd → (q.toNat < 13 ∨ 16 ≤ q.toNat) →
      read_gpr 64 q (target.isa.run body.length s) = read_gpr 64 q s) ∧
    read_gpr 64 rd (target.isa.run body.length s) = F x y z

theorem nat_seq {pre : List ArmInst} {x : ArmInst} {ra rb rd : BitVec 5}
    {F : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64}
    (h : ∀ s a0 X Y Z, AsmAt s a0 (pre ++ [x]) → read_pc s = a0 → read_err s = StateError.None →
      read_gpr 64 ra s = X → read_gpr 64 rb s = Y → read_gpr 64 rd s = Z →
      Straight s a0 pre.length (target.isa.run pre.length s) ∧
      read_pc (target.isa.run pre.length s) = a0 + BitVec.ofNat 64 (4 * pre.length) ∧
      KeepsNonScratch s (target.isa.run pre.length s) ∧
      RegWrite (target.isa.run pre.length s) (exec_inst x (target.isa.run pre.length s)) rd
        (F X Y Z)) :
    NatOK (pre ++ [x]) ra rb rd F := by
  intro s a0 X Y Z hasm hpc herr hx hy hz
  obtain ⟨S, P, K, Fr, Pw, G⟩ := h s a0 X Y Z hasm hpc herr hx hy hz
  have hs : stepi (target.isa.run pre.length s) = exec_inst x (target.isa.run pre.length s) := by
    have := S.next hasm (by simp) herr P
    simpa using this
  rw [← hs] at Fr Pw G
  have hrun : target.isa.run (pre ++ [x]).length s = stepi (target.isa.run pre.length s) := by
    rw [List.length_append, List.length_singleton, run_add]; rfl
  rw [hrun]
  refine ⟨?_, ?_, fun q hq hq' => ?_, ?_⟩
  · have := S.snoc P Fr
    simpa [run_add, run_one] using this
  · rw [Pw, P, pc4]; simp
  · rw [G, if_neg hq, K q hq']
  · rw [G, if_pos rfl]

theorem nat_one {x : ArmInst} {ra rb rd : BitVec 5}
    {F : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64}
    (hx : ∀ s, RegWrite s (exec_inst x s) rd (F (read_gpr 64 ra s) (read_gpr 64 rb s)
      (read_gpr 64 rd s))) :
    NatOK [x] ra rb rd F := by
  have := @nat_seq [] x ra rb rd F (fun s a0 X Y Z _ hpc _ hx' hy hz => by
    refine ⟨Straight.zero hpc, by show read_pc s = _; simpa using hpc, fun _ _ => rfl, ?_⟩
    rw [← hx', ← hy, ← hz]; exact hx s)
  simpa using this

/-- From the native form to `BodyOK`, when the operands are PVM registers. -/
theorem bodyOK_of_nat {body : List ArmInst} {a b d : PVM.RegIdx}
    {F : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64} {φ : PVM.Regs} {u : UInt64}
    (h : NatOK body (regMap a) (regMap b) (regMap d) F)
    (hu : F (φ.get a).toBitVec (φ.get b).toBitVec (φ.get d).toBitVec = u.toBitVec) :
    BodyOK body φ (φ.set d u) := by
  intro s a0 hasm hpc herr hregs
  obtain ⟨S, P, K, G⟩ := h s a0 _ _ _ hasm hpc herr (hregs a) (hregs b) (hregs d)
  refine ⟨S, P, fun k => ?_, fun r hr => ?_⟩
  · show read_gpr 64 (regMap k) _ = _
    rw [Spec.Pvm.regs_get_set]
    by_cases hk : k = d
    · subst hk; rw [G, hu]; simp
    · rw [if_neg hk, K _ (fun e => hk (regMap_injective e)) (.inl (regMap_lt k))]; exact hregs k
  · exact K r (regMap_ne_of_ge (by omega) |> fun h e => h e.symm) (.inr hr)

theorem regWrite_movk (s : ArmState) (r : BitVec 5) (hr : r ≠ 31#5) (hw : BitVec 2) (v : BitVec 16) :
    RegWrite s (exec_inst (movk r hw v) s) r
      (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 v (read_gpr 64 r s)) := by
  rw [exec_movk s r hr hw v]
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

theorem regWrite_movz (s : ArmState) (r : BitVec 5) (hr : r ≠ 31#5) (hw : BitVec 2) (v : BitVec 16) :
    RegWrite s (exec_inst (movz r hw v) s) r (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 v 0#64) := by
  rw [exec_movz s r hr hw v]
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

/-- `MOVZ/MOVK×3` into X14 builds the constant `x`, keeping every non-scratch register. -/
theorem movConst_run (s : ArmState) (a0 x : BitVec 64) {rest : List ArmInst}
    (hasm : AsmAt s a0 (movConst scratch1 x ++ rest)) (hpc : read_pc s = a0)
    (herr : read_err s = StateError.None) :
    Straight s a0 4 (target.isa.run 4 s) ∧ read_pc (target.isa.run 4 s) = a0 + BitVec.ofNat 64 (4 * 4) ∧
      KeepsNonScratch s (target.isa.run 4 s) ∧ read_gpr 64 scratch1 (target.isa.run 4 s) = x := by
  have h14 : scratch1 ≠ 31#5 := by decide
  have hr : 13 ≤ scratch1.toNat ∧ scratch1.toNat < 16 := by decide
  have hl : ∀ k, k < 4 → k < (movConst scratch1 x ++ rest).length := fun k hk => by
    simp [movConst]; omega
  obtain ⟨S1, P1, K1, G1⟩ := straight_one_scratch hasm hpc herr hr
    (by simpa [movConst] using regWrite_movz s scratch1 h14 0 (x.extractLsb' 0 16))
  obtain ⟨S2, P2, K2, G2, -⟩ := S1.scratch hasm (hl 1 (by omega)) herr P1 K1 hr
    (by simpa [movConst] using regWrite_movk (target.isa.run 1 s) scratch1 h14 1 (x.extractLsb' 16 16))
  obtain ⟨S3, P3, K3, G3, -⟩ := S2.scratch hasm (hl 2 (by omega)) herr P2 K2 hr
    (by simpa [movConst] using regWrite_movk (stepi (target.isa.run 1 s)) scratch1 h14 2 (x.extractLsb' 32 16))
  obtain ⟨S4, P4, K4, G4, -⟩ := S3.scratch hasm (hl 3 (by omega)) herr P3 K3 hr
    (by simpa [movConst] using regWrite_movk (stepi (stepi (target.isa.run 1 s))) scratch1 h14 3 (x.extractLsb' 48 16))
  refine ⟨S4, P4, K4, ?_⟩
  show read_gpr 64 scratch1 (stepi (stepi (stepi (target.isa.run 1 s)))) = x
  rw [G4, G3, G2, G1]
  exact partInstall4 x

/-- An immediate row: X14 := x, then a native body reading X14 and PVM registers. -/
theorem bodyOK_imm {body : List ArmInst} {ra rb : BitVec 5} {d : PVM.RegIdx}
    {F : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64} {φ : PVM.Regs} {u : UInt64}
    {x : BitVec 64} (h : NatOK body ra rb (regMap d) F)
    (hval : ∀ s, RegsRel target s φ → read_gpr 64 scratch1 s = x →
      F (read_gpr 64 ra s) (read_gpr 64 rb s) (read_gpr 64 (regMap d) s) = u.toBitVec) :
    BodyOK (movConst scratch1 x ++ body) φ (φ.set d u) := by
  intro s a0 hasm hpc herr hregs
  obtain ⟨S4, P4, K4, G4⟩ := movConst_run s a0 x hasm hpc herr
  have hreg4 : RegsRel target (target.isa.run 4 s) φ := fun k =>
    (K4 _ (.inl (regMap_lt k))).trans (hregs k)
  have hasm4 : AsmAt (target.isa.run 4 s) (a0 + BitVec.ofNat 64 (4 * 4)) body := by
    have := AsmAt.of_frame S4.frame hasm.append_right
    simpa [movConst] using this
  obtain ⟨S, P, K, G⟩ := h _ _ _ _ _ hasm4 P4 (S4.frame.2.2.trans herr) rfl rfl rfl
  have hlen : (movConst scratch1 x ++ body).length = 4 + body.length := by
    simp [movConst]; omega
  have hrun : target.isa.run (movConst scratch1 x ++ body).length s =
      target.isa.run body.length (target.isa.run 4 s) := by
    rw [hlen, run_add]
  rw [hrun, hlen]
  refine ⟨?_, ?_, fun k => ?_, fun r hr => ?_⟩
  · have := S4.append S
    rw [← run_add] at this ⊢
    exact this
  · rw [P, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [movConst]; omega
  · show read_gpr 64 (regMap k) _ = _
    rw [Spec.Pvm.regs_get_set]
    by_cases hk : k = d
    · subst hk; rw [G, hval _ hreg4 G4]; simp
    · rw [if_neg hk, K _ (fun e => hk (regMap_injective e)) (.inl (regMap_lt k))]; exact hreg4 k
  · rw [K r (regMap_ne_of_ge (by omega) |> fun h e => h e.symm) (.inr hr), K4 r (.inr hr)]

/-- jam-lean's row, as a function of the 64-bit register values. -/
def rowBv (op : PVM.ThreeRegOp) (x y z : BitVec 64) : BitVec 64 :=
  (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec

theorem rowBv_toBitVec (op : PVM.ThreeRegOp) (x y z : UInt64) :
    rowBv op x.toBitVec y.toBitVec z.toBitVec =
      (UInt64.ofNat (PVM.Exec.threeRegAlu op x.toNat y.toNat z.toNat)).toBitVec := rfl

theorem rowBv_eq (op : PVM.ThreeRegOp) (x y z : BitVec 64) :
    rowBv op x y z = rowBv op (UInt64.ofBitVec x).toBitVec (UInt64.ofBitVec y).toBitVec
      (UInt64.ofBitVec z).toBitVec := rfl

/-! Row values on bit vectors (from `Spec/Recomp/AluBv.lean`). -/
section rowvals
variable (x y z : BitVec 64)
open Spec.Pvm

private theorem ub (x : BitVec 64) : (UInt64.ofBitVec x).toBitVec = x := rfl

theorem rv_add64 : rowBv .add64 x y z = x + y := by
  rw [rowBv_eq, rowBv_toBitVec, row_add64_bv] <;> rfl
theorem rv_sub64 : rowBv .sub64 x y z = x - y := by
  rw [rowBv_eq, rowBv_toBitVec, row_sub64_bv] <;> rfl
theorem rv_mul64 : rowBv .mul64 x y z = x * y := by
  rw [rowBv_eq, rowBv_toBitVec, row_mul64_bv] <;> rfl
theorem rv_and : rowBv .and x y z = x &&& y := by
  rw [rowBv_eq, rowBv_toBitVec, row_and_bv] <;> rfl
theorem rv_andInv : rowBv .andInv x y z = x &&& ~~~y := by
  rw [rowBv_eq, rowBv_toBitVec, row_andInv_bv] <;> rfl
theorem rv_or : rowBv .or x y z = x ||| y := by
  rw [rowBv_eq, rowBv_toBitVec, row_or_bv] <;> rfl
theorem rv_orInv : rowBv .orInv x y z = x ||| ~~~y := by
  rw [rowBv_eq, rowBv_toBitVec, row_orInv_bv] <;> rfl
theorem rv_xor : rowBv .xor x y z = x ^^^ y := by
  rw [rowBv_eq, rowBv_toBitVec, row_xor_bv] <;> rfl
theorem rv_xnor : rowBv .xnor x y z = x ^^^ ~~~y := by
  rw [rowBv_eq, rowBv_toBitVec, row_xnor_bv]
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_not, BitVec.getElem_xor]
  cases x[i] <;> cases y[i] <;> rfl
theorem rv_shloL64 : rowBv .shloL64 x y z = x <<< (y.toNat % 64) := by
  rw [rowBv_eq, rowBv_toBitVec, row_shloL64_bv] <;> rfl
theorem rv_shloR64 : rowBv .shloR64 x y z = x >>> (y.toNat % 64) := by
  rw [rowBv_eq, rowBv_toBitVec, row_shloR64_bv] <;> rfl
theorem rv_sharR64 : rowBv .sharR64 x y z = x.sshiftRight (y.toNat % 64) := by
  rw [rowBv_eq, rowBv_toBitVec, row_sharR64_bv] <;> rfl
theorem rv_rotR64 : rowBv .rotR64 x y z = x.rotateRight (y.toNat % 64) := by
  rw [rowBv_eq, rowBv_toBitVec, row_rotR64_bv] <;> rfl
theorem rv_rotL64 : rowBv .rotL64 x y z = x.rotateLeft (y.toNat % 64) := by
  rw [rowBv_eq, rowBv_toBitVec, row_rotL64_bv] <;> rfl
theorem rv_cmovIz : rowBv .cmovIz x y z = if y = 0#64 then x else z := by
  rw [rowBv_eq, rowBv_toBitVec, row_cmovIz_bv] <;> rfl
theorem rv_cmovNz : rowBv .cmovNz x y z = if y = 0#64 then z else x := by
  rw [rowBv_eq, rowBv_toBitVec, row_cmovNz_bv] <;> rfl
theorem rv_setLtU : rowBv .setLtU x y z = if x.ult y then 1#64 else 0#64 := by
  rw [rowBv_eq, rowBv_toBitVec, row_setLtU_bv] <;> rfl
theorem rv_setLtS : rowBv .setLtS x y z = if x.slt y then 1#64 else 0#64 := by
  rw [rowBv_eq, rowBv_toBitVec, row_setLtS_bv] <;> rfl
theorem rv_maxU : rowBv .maxU x y z = if x.ult y then y else x := by
  rw [rowBv_eq, rowBv_toBitVec, row_maxU_bv] <;> rfl
theorem rv_minU : rowBv .minU x y z = if x.ult y then x else y := by
  rw [rowBv_eq, rowBv_toBitVec, row_minU_bv] <;> rfl
theorem rv_max : rowBv .max x y z = if x.slt y then y else x := by
  rw [rowBv_eq, rowBv_toBitVec, row_max_bv] <;> rfl
theorem rv_min : rowBv .min x y z = if x.slt y then x else y := by
  rw [rowBv_eq, rowBv_toBitVec, row_min_bv] <;> rfl
theorem rv_add32 : rowBv .add32 x y z = BitVec.signExtend 64 (x.setWidth 32 + y.setWidth 32) := by
  rw [rowBv_eq, rowBv_toBitVec, row_add32_bv] <;> rfl
theorem rv_sub32 : rowBv .sub32 x y z = BitVec.signExtend 64 (x.setWidth 32 - y.setWidth 32) := by
  rw [rowBv_eq, rowBv_toBitVec, row_sub32_bv] <;> rfl
theorem rv_mul32 : rowBv .mul32 x y z = BitVec.signExtend 64 (x.setWidth 32 * y.setWidth 32) := by
  rw [rowBv_eq, rowBv_toBitVec, row_mul32_bv] <;> rfl
theorem rv_shloL32 : rowBv .shloL32 x y z = BitVec.signExtend 64 (x.setWidth 32 <<< (y.toNat % 32)) := by
  rw [rowBv_eq, rowBv_toBitVec, row_shloL32_bv] <;> rfl
theorem rv_shloR32 : rowBv .shloR32 x y z = BitVec.signExtend 64 (x.setWidth 32 >>> (y.toNat % 32)) := by
  rw [rowBv_eq, rowBv_toBitVec, row_shloR32_bv] <;> rfl
theorem rv_rotR32 : rowBv .rotR32 x y z =
    BitVec.signExtend 64 ((x.setWidth 32).rotateRight (y.toNat % 32)) := by
  rw [rowBv_eq, rowBv_toBitVec, row_rotR32_bv] <;> rfl
theorem rv_sharR32 : rowBv .sharR32 x y z =
    BitVec.signExtend 64 ((x.setWidth 32).sshiftRight (y.toNat % 32)) := by
  rw [rowBv_eq, rowBv_toBitVec, row_sharR32_bv] <;> rfl
theorem rv_divU64 : rowBv .divU64 x y z = if y = 0#64 then BitVec.allOnes 64 else x / y := by
  rw [rowBv_eq, rowBv_toBitVec, row_divU64_bv] <;> rfl
theorem rv_divS64 : rowBv .divS64 x y z = if y = 0#64 then BitVec.allOnes 64 else x.sdiv y := by
  rw [rowBv_eq, rowBv_toBitVec, row_divS64_bv] <;> rfl
theorem rv_remU64 : rowBv .remU64 x y z = x % y := by
  rw [rowBv_eq, rowBv_toBitVec, row_remU64_bv] <;> rfl
theorem rv_remS64 : rowBv .remS64 x y z = x.srem y := by
  rw [rowBv_eq, rowBv_toBitVec, row_remS64_bv] <;> rfl

end rowvals

/-! ## Native correctness, one-instruction bodies -/

section nat
variable {ra rb rd : BitVec 5} (hra : SrcOK ra) (hrb : SrcOK rb) (hrd : rd.toNat < 13)
include hra hrb hrd

theorem nat_add64 : NatOK (body3 .add64 ra rb rd) ra rb rd (rowBv .add64) :=
  nat_one fun s => by
    show RegWrite s (exec_inst (addReg rd ra rb) s) rd _
    rw [rv_add64, exec_addReg s rd ra rb (dst_ne31 hrd) hra.ne31 hrb.ne31]
    exact regWrite_regStep _ _ _
theorem nat_sub64 : NatOK (body3 .sub64 ra rb rd) ra rb rd (rowBv .sub64) :=
  nat_one fun s => by
    rw [rv_sub64]; exact exec_subReg s rd ra rb (dst_ne31 hrd) hra.ne31 hrb.ne31
theorem nat_mul64 : NatOK (body3 .mul64 ra rb rd) ra rb rd (rowBv .mul64) :=
  nat_one fun s => by
    have h := exec_madd s rd ra rb xzr (dst_ne31 hrd) hra.ne31 hrb.ne31
    have hz : read_gpr_zr 64 xzr s = 0#64 := by simp [read_gpr_zr, xzr]
    rw [hz, BitVec.zero_add] at h
    rw [rv_mul64]; exact h

theorem nat_log (op : PVM.ThreeRegOp) (opc : BitVec 2) (N : BitVec 1)
    (hopc : opc = 0#2 ∨ opc = 1#2 ∨ opc = 2#2) (hN : N = 0#1 ∨ N = 1#1)
    (hb : body3 op ra rb rd = [logReg opc N rd ra rb])
    (hv : ∀ x y z, rowBv op x y z = (DPR.exec_logical_shifted_reg_op (DPR.decode_op opc N) x y).1) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]; exact nat_one fun s => by
    rw [hv]; exact exec_logReg s opc N rd ra rb (dst_ne31 hrd) hra.ne31 hrb.ne31 hopc hN

theorem nat_shift (op : PVM.ThreeRegOp) (opcode : BitVec 6)
    (hop : opcode = 0b001000#6 ∨ opcode = 0b001001#6 ∨ opcode = 0b001010#6 ∨ opcode = 0b001011#6)
    (hb : body3 op ra rb rd = [shiftV opcode rd ra rb])
    (hv : ∀ x y z, rowBv op x y z = shift_reg x (decode_shift (opcode.extractLsb' 0 2))
      (BitVec.ofInt 6 (y.toInt % (64 : Nat)))) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]; exact nat_one fun s => by
    rw [hv]; exact exec_shiftV s opcode rd ra rb (dst_ne31 hrd) hra.ne31 hrb.ne31 hop

theorem nat_rotL64 : NatOK (body3 .rotL64 ra rb rd) ra rb rd (rowBv .rotL64) := by
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  obtain ⟨S, P, K, G⟩ := straight_one_scratch hasm hpc herr (by decide)
    (exec_negReg s scratch0 rb (by decide) hrb.ne31)
  refine ⟨S, P, K, ?_⟩
  have hw := exec_shiftV (target.isa.run 1 s) 0b001011#6 rd ra scratch0
    (dst_ne31 hrd) hra.ne31 (by decide) (by decide)
  have hra1 : read_gpr 64 ra (target.isa.run 1 s) = X := by
    rw [← hx]; exact (step_asm hasm hpc herr ▸ (exec_negReg s scratch0 rb (by decide) hrb.ne31).2.2 ra).trans
      (if_neg hra.ne13)
  rw [G, hra1, hy] at hw
  simp only [decode_shift, shift_reg, amount_toNat] at hw
  have e : BitVec.extractLsb' 0 2 (0b001011#6) = 0b11#2 := by decide
  rw [rv_rotL64, ← rotateRight_neg]
  simpa [e] using hw

theorem nat_cmov (op : PVM.ThreeRegOp) (cond : BitVec 4)
    (hb : body3 op ra rb rd = [cmpReg rb xzr] ++ [csel rd ra rd cond])
    (hval : ∀ (s : ArmState) (x y z : BitVec 64), read_flag .Z s = (if y = 0#64 then 1#1 else 0#1) →
      (if ConditionHolds cond s then x else z) = rowBv op x y z) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  obtain ⟨S, P, K, F⟩ := straight_one hasm hpc herr (exec_cmpZero s rb hrb.ne31)
  refine ⟨S, P, K, ?_⟩
  have hw := exec_csel (target.isa.run 1 s) rd ra rd cond (dst_ne31 hrd)
  simp only [read_gpr_zr, hra.ne31, dst_ne31 hrd, ne_eq, not_false_eq_true, ite_true] at hw
  rw [F.2.2.1 ra, F.2.2.1 rd, hx, hz] at hw
  have hv := hval (target.isa.run 1 s) X Y Z (by rw [F.2.2.2.2.1, cmp_z, hy])
  simp only [hv] at hw
  exact hw

theorem nat_cmpsel (op : PVM.ThreeRegOp) (cond : BitVec 4)
    (hb : body3 op ra rb rd = [cmpReg ra rb] ++ [csel rd ra rb cond])
    (hval : ∀ (s : ArmState) (x y z : BitVec 64), CmpFlags s x y →
      (if ConditionHolds cond s then x else y) = rowBv op x y z) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  obtain ⟨S, P, K, F⟩ := straight_one hasm hpc herr (exec_cmpReg s ra rb hra.ne31 hrb.ne31)
  refine ⟨S, P, K, ?_⟩
  have hw := exec_csel (target.isa.run 1 s) rd ra rb cond (dst_ne31 hrd)
  simp only [read_gpr_zr, hra.ne31, hrb.ne31, ne_eq, not_false_eq_true, ite_true] at hw
  rw [F.2.2.1 ra, F.2.2.1 rb, hx, hy] at hw
  have hf : CmpFlags (target.isa.run 1 s) X Y := by
    rw [← hx, ← hy]; exact ⟨F.2.2.2.1, F.2.2.2.2.1, F.2.2.2.2.2.1, F.2.2.2.2.2.2⟩
  have hv := hval (target.isa.run 1 s) X Y Z hf
  simp only [hv] at hw
  exact hw

theorem nat_setcc (op : PVM.ThreeRegOp) (cond : BitVec 4)
    (hb : body3 op ra rb rd = [cmpReg ra rb, movz scratch0 0 1#16] ++ [csel rd scratch0 xzr cond])
    (hval : ∀ (s : ArmState) (x y z : BitVec 64), CmpFlags s x y →
      (if ConditionHolds cond s then 1#64 else 0#64) = rowBv op x y z) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  obtain ⟨S1, P1, K1, F1⟩ := straight_one hasm hpc herr (exec_cmpReg s ra rb hra.ne31 hrb.ne31)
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
    have hw := exec_csel (target.isa.run 2 s) rd scratch0 xzr cond (dst_ne31 hrd)
    have h13 : read_gpr_zr 64 scratch0 (target.isa.run 2 s) = 1#64 := by
      simp only [read_gpr_zr, show scratch0 ≠ 31#5 by decide, ne_eq, not_false_eq_true, ite_true]
      rw [hrun2, G2, if_pos rfl]
    have hz0 : read_gpr_zr 64 xzr (target.isa.run 2 s) = 0#64 := by simp [read_gpr_zr, xzr]
    have hf : CmpFlags (target.isa.run 2 s) X Y := by
      unfold CmpFlags
      rw [hfl, hfl, hfl, hfl, ← hx, ← hy]
      exact ⟨F1.2.2.2.1, F1.2.2.2.2.1, F1.2.2.2.2.2.1, F1.2.2.2.2.2.2⟩
    rw [h13, hz0, hval _ X Y Z hf] at hw
    exact hw

theorem nat_sext32 (op : PVM.ThreeRegOp) (x1 : ArmInst)
    (V : BitVec 64 → BitVec 64 → BitVec 64)
    (hb : body3 op ra rb rd = (x1 :: (sext32Tail rd).1) ++ [(sext32Tail rd).2])
    (hx1 : ∀ s, RegWrite s (exec_inst x1 s) scratch0 (V (read_gpr 64 ra s) (read_gpr 64 rb s)))
    (hval : ∀ x y z, BitVec.signExtend 64 ((V x y).setWidth 32) = rowBv op x y z) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  obtain ⟨S1, P1, K1, G1⟩ := straight_one_scratch hasm hpc herr (by decide) (hx1 s)
  have h1 : (1 : Nat) < ((x1 :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]).length := by
    simp [sext32Tail]
  have h2 : (2 : Nat) < ((x1 :: (sext32Tail rd).1) ++ [(sext32Tail rd).2]).length := by
    simp [sext32Tail]
  have i1 : ((x1 :: (sext32Tail rd).1) ++ [(sext32Tail rd).2])[1]'h1 = movz scratch1 0 32#16 := rfl
  have i2 : ((x1 :: (sext32Tail rd).1) ++ [(sext32Tail rd).2])[2]'h2 =
      shiftV 0b001000#6 scratch0 scratch0 scratch1 := rfl
  obtain ⟨S2, P2, K2, G2, O2⟩ := S1.scratch hasm h1 herr P1 K1 (r := scratch1) (by decide)
    (i1 ▸ exec_movz_32 (target.isa.run 1 s))
  have hw3 := exec_shiftV (stepi (target.isa.run 1 s)) 0b001000#6 scratch0 scratch0 scratch1
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨S3, P3, K3, G3, O3⟩ := S2.scratch hasm h2 herr P2 K2 (r := scratch0) (by decide)
    (i2 ▸ hw3)
  have hrun : target.isa.run (x1 :: (sext32Tail rd).1).length s =
      stepi (stepi (target.isa.run 1 s)) := by
    simp only [sext32Tail, List.length_cons, List.length_nil]
    show target.isa.run (1 + 1 + 1) s = _
    rw [run_add, run_add]; rfl
  rw [hrun]
  refine ⟨S3, P3, K3, ?_⟩
  have hw := exec_shiftV (stepi (stepi (target.isa.run 1 s))) 0b001010#6 rd scratch0 scratch1
    (dst_ne31 hrd) (by decide) (by decide) (by decide)
  have g14 : read_gpr 64 scratch1 (stepi (stepi (target.isa.run 1 s))) = 32#64 := by
    rw [O3 _ (by decide), G2]
  rw [G3, g14, O2 _ (by decide), G1, G2, hx, hy] at hw
  simp only [decode_shift, shift_reg, amount_toNat] at hw
  have e1 : BitVec.extractLsb' 0 2 (0b001010#6) = 0b10#2 := by decide
  have e2 : BitVec.extractLsb' 0 2 (0b001000#6) = 0b00#2 := by decide
  simp only [e1, e2, show (32#64).toNat % 64 = 32 by decide] at hw
  rw [← hval X Y Z, ← sext_via_shifts]
  exact hw

theorem nat_rem (op : PVM.ThreeRegOp) (sgn : Bool)
    (hb : body3 op ra rb rd = [divReg sgn scratch0 ra rb] ++ [msub rd scratch0 rb ra])
    (hval : ∀ x y z, x - (if sgn then x.sdiv y else x.udiv y) * y = rowBv op x y z) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  have hd := exec_divReg s sgn scratch0 ra rb (by decide) hra.ne31 hrb.ne31
  obtain ⟨S, P, K, G⟩ := straight_one_scratch hasm hpc herr (by decide) hd
  refine ⟨S, P, K, ?_⟩
  have hs : target.isa.run 1 s = exec_inst (divReg sgn scratch0 ra rb) s := step_asm hasm hpc herr
  have hw := exec_msub (target.isa.run 1 s) rd scratch0 rb ra
    (dst_ne31 hrd) (by decide) hrb.ne31 hra.ne31
  have ha1 : read_gpr 64 ra (target.isa.run 1 s) = X := by
    rw [hs, hd.2.2 ra, if_neg hra.ne13, hx]
  have hb1 : read_gpr 64 rb (target.isa.run 1 s) = Y := by
    rw [hs, hd.2.2 rb, if_neg hrb.ne13, hy]
  rw [G, ha1, hb1, hx, hy] at hw
  rw [← hval X Y Z]; exact hw

theorem nat_div (op : PVM.ThreeRegOp) (sgn : Bool)
    (hb : body3 op ra rb rd = [divReg sgn scratch0 ra rb, cmpReg rb xzr] ++
      [csinv rd scratch0 xzr 0b0001#4])
    (hval : ∀ x y z, (if y = 0#64 then BitVec.allOnes 64
      else if sgn then x.sdiv y else x.udiv y) = rowBv op x y z) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  rw [hb]
  refine nat_seq fun s a0 X Y Z hasm hpc herr hx hy hz => ?_
  have hd := exec_divReg s sgn scratch0 ra rb (by decide) hra.ne31 hrb.ne31
  obtain ⟨S1, P1, K1, G1⟩ := straight_one_scratch hasm hpc herr (by decide) hd
  have hs : target.isa.run 1 s = exec_inst (divReg sgn scratch0 ra rb) s := step_asm hasm hpc herr
  have hb1 : read_gpr 64 rb (target.isa.run 1 s) = Y := by
    rw [hs, hd.2.2 rb, if_neg hrb.ne13, hy]
  have h1 : (1 : Nat) < ([divReg sgn scratch0 ra rb, cmpReg rb xzr] ++
      [csinv rd scratch0 xzr 0b0001#4]).length := by simp
  have i1 : ([divReg sgn scratch0 ra rb, cmpReg rb xzr] ++
      [csinv rd scratch0 xzr 0b0001#4])[1]'h1 = cmpReg rb xzr := rfl
  obtain ⟨S2, P2, R2, F2⟩ := S1.flag hasm h1 herr P1
    (i1 ▸ exec_cmpZero (target.isa.run 1 s) rb hrb.ne31)
  have hrun : target.isa.run [divReg sgn scratch0 ra rb, cmpReg rb xzr].length s =
      stepi (target.isa.run 1 s) := by
    show target.isa.run (1 + 1) s = _; rw [run_add]; rfl
  rw [hrun]
  refine ⟨S2, P2, fun q hq => (R2 q).trans (K1 q hq), ?_⟩
  have hw := exec_csinv (stepi (target.isa.run 1 s)) rd scratch0 xzr 0b0001#4 (dst_ne31 hrd)
  have h13 : read_gpr_zr 64 scratch0 (stepi (target.isa.run 1 s)) =
      if sgn then X.sdiv Y else X.udiv Y := by
    simp only [read_gpr_zr, show scratch0 ≠ 31#5 by decide, ne_eq, not_false_eq_true, ite_true]
    rw [R2, G1, hx, hy]
  have hz0 : read_gpr_zr 64 xzr (stepi (target.isa.run 1 s)) = 0#64 := by simp [read_gpr_zr, xzr]
  have hZ : read_flag .Z (stepi (target.isa.run 1 s)) = if Y = 0#64 then 1#1 else 0#1 := by
    rw [F2.2.2.2.2.1, cmp_z, hb1]
  rw [h13, hz0, cond_ne, hZ] at hw
  rw [← hval X Y Z]
  by_cases hy0 : Y = 0#64
  · simp only [hy0, ite_true] at hw ⊢; simpa using hw
  · simp only [hy0, ite_false] at hw ⊢; simpa using hw

theorem nat_body3 (op : PVM.ThreeRegOp) (hop : op ∈ threeRegCovered) :
    NatOK (body3 op ra rb rd) ra rb rd (rowBv op) := by
  simp only [threeRegCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact nat_add64 hra hrb hrd
  · exact nat_sub64 hra hrb hrd
  · exact nat_mul64 hra hrb hrd
  · exact nat_log hra hrb hrd .and 0 0 (by decide) (by decide) rfl fun x y z => by rw [rv_and]; rfl
  · exact nat_log hra hrb hrd .andInv 0 1 (by decide) (by decide) rfl fun x y z => by rw [rv_andInv]; rfl
  · exact nat_log hra hrb hrd .or 1 0 (by decide) (by decide) rfl fun x y z => by rw [rv_or]; rfl
  · exact nat_log hra hrb hrd .orInv 1 1 (by decide) (by decide) rfl fun x y z => by rw [rv_orInv]; rfl
  · exact nat_log hra hrb hrd .xor 2 0 (by decide) (by decide) rfl fun x y z => by rw [rv_xor]; rfl
  · exact nat_log hra hrb hrd .xnor 2 1 (by decide) (by decide) rfl fun x y z => by rw [rv_xnor]; rfl
  · exact nat_shift hra hrb hrd .shloL64 _ (by decide) rfl fun x y z => by
      rw [rv_shloL64]; simp only [decode_shift, shift_reg, amount_toNat]; rfl
  · exact nat_shift hra hrb hrd .shloR64 _ (by decide) rfl fun x y z => by
      rw [rv_shloR64]; simp only [decode_shift, shift_reg, amount_toNat]; rfl
  · exact nat_shift hra hrb hrd .rotR64 _ (by decide) rfl fun x y z => by
      rw [rv_rotR64]; simp only [decode_shift, shift_reg, amount_toNat]; rfl
  · exact nat_cmov hra hrb hrd .cmovIz _ rfl fun s x y z hZ => by
      rw [cond_eq, hZ, rv_cmovIz]; by_cases h : y = 0#64 <;> simp [h]
  · exact nat_cmov hra hrb hrd .cmovNz _ rfl fun s x y z hZ => by
      rw [cond_ne, hZ, rv_cmovNz]; by_cases h : y = 0#64 <;> simp [h]
  · exact nat_setcc hra hrb hrd .setLtU _ rfl fun s x y z hf => by
      rw [cond_cc, cmpFlags_ult hf, rv_setLtU]; by_cases h : x.ult y <;> simp [h]
  · exact nat_setcc hra hrb hrd .setLtS _ rfl fun s x y z hf => by
      rw [cond_lt, cmpFlags_slt hf, rv_setLtS]; by_cases h : x.slt y <;> simp [h]
  · exact nat_cmpsel hra hrb hrd .maxU _ rfl fun s x y z hf => by
      rw [cond_cs, cmpFlags_ult hf, rv_maxU]; by_cases h : x.ult y <;> simp [h]
  · exact nat_cmpsel hra hrb hrd .minU _ rfl fun s x y z hf => by
      rw [cond_cc, cmpFlags_ult hf, rv_minU]; by_cases h : x.ult y <;> simp [h]
  · exact nat_cmpsel hra hrb hrd .max _ rfl fun s x y z hf => by
      rw [cond_ge, cmpFlags_slt hf, rv_max]; by_cases h : x.slt y <;> simp [h]
  · exact nat_cmpsel hra hrb hrd .min _ rfl fun s x y z hf => by
      rw [cond_lt, cmpFlags_slt hf, rv_min]; by_cases h : x.slt y <;> simp [h]
  · exact nat_shift hra hrb hrd .sharR64 _ (by decide) rfl fun x y z => by
      rw [rv_sharR64]; simp only [decode_shift, shift_reg, amount_toNat]; rfl
  · exact nat_rotL64 hra hrb hrd
  · exact nat_sext32 hra hrb hrd .add32 _ (fun x y => x + y) rfl
      (fun s => by rw [exec_addReg s _ _ _ (by decide) hra.ne31 hrb.ne31]; exact regWrite_regStep _ _ _)
      (fun x y z => by rw [rv_add32]; congr 1; apply BitVec.eq_of_toNat_eq; simp)
  · exact nat_sext32 hra hrb hrd .sub32 _ (fun x y => x - y) rfl
      (fun s => exec_subReg s _ _ _ (by decide) hra.ne31 hrb.ne31)
      (fun x y z => by
        rw [rv_sub32]; congr 1; apply BitVec.eq_of_toNat_eq
        have := y.isLt; simp [BitVec.toNat_sub]; omega)
  · exact nat_sext32 hra hrb hrd .mul32 _ (fun x y => x * y) rfl
      (fun s => by
        have h := exec_madd s scratch0 ra rb xzr (by decide) hra.ne31 hrb.ne31
        have hz : read_gpr_zr 64 xzr s = 0#64 := by simp [read_gpr_zr, xzr]
        rw [hz, BitVec.zero_add] at h; exact h)
      (fun x y z => by rw [rv_mul32]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_mod])
  · exact nat_sext32 hra hrb hrd .shloL32 _
      (fun x y => BitVec.setWidth 64 (shift_reg (x.setWidth 32) (decode_shift ((0b001000#6 : BitVec 6).extractLsb' 0 2))
        (BitVec.ofInt 6 ((y.setWidth 32).toInt % (32 : Nat))))) rfl
      (fun s => exec_shiftVW s 0b001000#6 scratch0 ra rb (by decide) hra.ne31 hrb.ne31 (by decide))
      (fun x y z => by
        rw [setWidth_setWidth_32, rv_shloL32]
        simp only [decode_shift, shift_reg, amount32_toNat]
        try (congr 2; simp))
  · exact nat_sext32 hra hrb hrd .shloR32 _
      (fun x y => BitVec.setWidth 64 (shift_reg (x.setWidth 32) (decode_shift ((0b001001#6 : BitVec 6).extractLsb' 0 2))
        (BitVec.ofInt 6 ((y.setWidth 32).toInt % (32 : Nat))))) rfl
      (fun s => exec_shiftVW s 0b001001#6 scratch0 ra rb (by decide) hra.ne31 hrb.ne31 (by decide))
      (fun x y z => by
        rw [setWidth_setWidth_32, rv_shloR32]
        simp only [decode_shift, shift_reg, amount32_toNat]
        try (congr 2; simp))
  · exact nat_sext32 hra hrb hrd .rotR32 _
      (fun x y => BitVec.setWidth 64 (shift_reg (x.setWidth 32) (decode_shift ((0b001011#6 : BitVec 6).extractLsb' 0 2))
        (BitVec.ofInt 6 ((y.setWidth 32).toInt % (32 : Nat))))) rfl
      (fun s => exec_shiftVW s 0b001011#6 scratch0 ra rb (by decide) hra.ne31 hrb.ne31 (by decide))
      (fun x y z => by
        rw [setWidth_setWidth_32, rv_rotR32]
        simp only [decode_shift, shift_reg, amount32_toNat]
        try (congr 2; simp))
  · exact nat_div hra hrb hrd .divU64 false rfl fun x y z => by rw [rv_divU64]; rfl
  · exact nat_div hra hrb hrd .divS64 true rfl fun x y z => by rw [rv_divS64]; rfl
  · exact nat_rem hra hrb hrd .remU64 false rfl fun x y z => by
      rw [rv_remU64]; exact sub_udiv_mul _ _
  · exact nat_rem hra hrb hrd .remS64 true rfl fun x y z => by
      rw [rv_remS64]; exact sub_sdiv_mul _ _
  · exact nat_sext32 hra hrb hrd .sharR32 _
      (fun x y => BitVec.setWidth 64 (shift_reg (x.setWidth 32) (decode_shift ((0b001010#6 : BitVec 6).extractLsb' 0 2))
        (BitVec.ofInt 6 ((y.setWidth 32).toInt % (32 : Nat))))) rfl
      (fun s => exec_shiftVW s 0b001010#6 scratch0 ra rb (by decide) hra.ne31 hrb.ne31 (by decide))
      (fun x y z => by
        rw [setWidth_setWidth_32, rv_sharR32]
        simp only [decode_shift, shift_reg, amount32_toNat]
        try (congr 2; simp))

end nat

theorem regMap_src (k : PVM.RegIdx) : SrcOK (regMap k) := .inl (regMap_lt k)

theorem body3_ne {ra rb rd : BitVec 5} (hra : SrcOK ra) (hrb : SrcOK rb) (op : PVM.ThreeRegOp)
    (hop : op ∈ threeRegCovered) : body3 op ra rb rd ≠ [] := by
  simp only [threeRegCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [body3, nat1]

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
  have hemit : emitAlu c = aluBody (.threeReg op a b d) := by simp only [emitAlu, hins]
  rw [hemit] at hasm hexit hcont
  exact alu_template hctx hterm (hne a b d) (Spec.Pvm.freeStep_threeReg P i φ μ op a b d hdec)
    (hbody a b d φ) hasm hat hexit (hcont hterm)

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
  have hemit : emitAlu c = aluBody (.twoReg op d a) := by simp only [emitAlu, hins]
  rw [hemit] at hasm hexit hcont
  exact alu_template hctx hterm (hne d a) (Spec.Pvm.freeStep_twoReg P i φ μ op d a hdec)
    (hbody d a φ) hasm hat hexit (hcont hterm)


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

/-- The two-register rows covered so far. -/
def twoRegCovered : List PVM.TwoRegOp := [.moveReg, .zeroExtend16, .signExtend8, .signExtend16]

/-! ## Two-register-immediate rows -/

/-- The template theorem for every two-register-immediate row whose body meets `BodyOK` with
    jam-lean's result `G` (where `twoRegImmAlu` gives `some (G …)`). -/
theorem twoRegImm_template (op : PVM.TwoRegImmOp) (G : UInt64 → UInt64 → UInt64 → Nat)
    (hG : ∀ pa pb x : UInt64, PVM.Exec.twoRegImmAlu op pa.toNat pb.toNat x.toNat = some (G pa pb x))
    (hne : ∀ a b x, aluBody (.twoRegImm op a b x) ≠ [])
    (hbody : ∀ a b x φ, BodyOK (aluBody (.twoRegImm op a b x)) φ
      (φ.set a (UInt64.ofNat (G (φ.get a) (φ.get b) x))))
    {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (a b : PVM.RegIdx) (x : UInt64) (hins : c.ins = .twoRegImm op a b x)
    (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hcont : c.term = false →
      c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitAlu c).length)) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hdec : P.decode i = some (.twoRegImm op a b x) := hins ▸ hctx.2.2.1
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_twoRegImm P i _ a b x hdec
  have hemit : emitAlu c = aluBody (.twoRegImm op a b x) := by simp only [emitAlu, hins]
  rw [hemit] at hasm hexit hcont
  exact alu_template hctx hterm (hne a b x)
    (Spec.Pvm.freeStep_twoRegImm P i φ μ op a b x _ (hG (φ.get a) (φ.get b) x) hdec)
    (hbody a b x φ) hasm hat hexit (hcont hterm)

/-- The two-register-immediate rows covered so far: every row whose three-register form is
    covered. -/
def twoRegImmCovered : List PVM.TwoRegImmOp :=
  [.addImm32, .andImm, .xorImm, .orImm, .mulImm32, .setLtUImm, .setLtSImm, .shloLImm32,
    .shloRImm32, .sharRImm32, .sharRImmAlt32, .negAddImm32, .setGtUImm, .setGtSImm, .shloLImmAlt32, .shloRImmAlt32,
    .cmovIzImm, .cmovNzImm, .addImm64, .mulImm64, .shloLImm64, .shloRImm64, .sharRImm64,
    .negAddImm64, .shloLImmAlt64, .shloRImmAlt64, .sharRImmAlt64, .rotR64Imm, .rotR64ImmAlt,
    .rotR32Imm, .rotR32ImmAlt]

theorem immMap_covered (op : PVM.TwoRegImmOp) (hop : op ∈ twoRegImmCovered) :
    ∃ op' k, Spec.Pvm.immMap op = some (op', k) ∧ op' ∈ threeRegCovered ∧
      (k ≠ .cmov → op' ≠ .cmovIz ∧ op' ≠ .cmovNz) := by
  simp only [twoRegImmCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, by decide, by decide⟩

theorem imm_template_args (op : PVM.TwoRegImmOp) (hop : op ∈ twoRegImmCovered) :
    ∃ op' k, Spec.Pvm.immMap op = some (op', k) ∧
    (∀ a b x, aluBody (.twoRegImm op a b x) ≠ []) ∧
    (∀ (a b : PVM.RegIdx) (x : UInt64) (φ : PVM.Regs), BodyOK (aluBody (.twoRegImm op a b x)) φ
      (φ.set a (UInt64.ofNat (PVM.Exec.threeRegAlu op'
        (Spec.Pvm.immArgs k (φ.get a).toNat (φ.get b).toNat x.toNat).1
        (Spec.Pvm.immArgs k (φ.get a).toNat (φ.get b).toNat x.toNat).2.1
        (Spec.Pvm.immArgs k (φ.get a).toNat (φ.get b).toNat x.toNat).2.2)))) := by
  obtain ⟨op', k, hm, hc, hk⟩ := immMap_covered op hop
  refine ⟨op', k, hm, fun a b x => ?_, fun a b x φ => ?_⟩
  · cases k <;> simp only [aluBody, hm] <;> simp [movConst]
  · have h14 : SrcOK scratch1 := .inr rfl
    cases k with
    | bx =>
      simp only [aluBody, hm]
      refine bodyOK_imm (nat_body3 (regMap_src b) h14 (regMap_lt a) op' hc) fun s hregs hx => ?_
      have hb' : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      rw [hb', hx]
      show (UInt64.ofNat _).toBitVec = _
      simp only [Spec.Pvm.immArgs]
      rw [Spec.Pvm.threeRegAlu_indep op' (hk (by decide)).1 (hk (by decide)).2]
      rfl
    | xb =>
      simp only [aluBody, hm]
      refine bodyOK_imm (nat_body3 h14 (regMap_src b) (regMap_lt a) op' hc) fun s hregs hx => ?_
      have hb' : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      rw [hb', hx]
      show (UInt64.ofNat _).toBitVec = _
      simp only [Spec.Pvm.immArgs]
      rw [Spec.Pvm.threeRegAlu_indep op' (hk (by decide)).1 (hk (by decide)).2]
      rfl
    | cmov =>
      simp only [aluBody, hm]
      refine bodyOK_imm (nat_body3 h14 (regMap_src b) (regMap_lt a) op' hc) fun s hregs hx => ?_
      have hb' : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      have ha' : read_gpr 64 (regMap a) s = (φ.get a).toBitVec := hregs a
      rw [hb', hx, ha']
      rfl

/-! ## `load_imm` and `load_imm_64` -/

/-- A register write extends a straight run; every other register is kept. -/
theorem Straight.write {s s' : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Straight s a m s') (hasm : AsmAt s a xs) (hm : m < xs.length)
    (herr : read_err s = StateError.None) (hpc : read_pc s' = a + BitVec.ofNat 64 (4 * m))
    {r : BitVec 5} {v : BitVec 64} (hx : RegWrite s' (exec_inst xs[m] s') r v) :
    Straight s a (m + 1) (stepi s') ∧ read_pc (stepi s') = a + BitVec.ofNat 64 (4 * (m + 1)) ∧
      read_gpr 64 r (stepi s') = v ∧ ∀ q, q ≠ r → read_gpr 64 q (stepi s') = read_gpr 64 q s' := by
  have hs := h.next hasm hm herr hpc
  rw [← hs] at hx
  refine ⟨h.snoc hpc hx.1, by rw [hx.2.1, hpc, pc4], ?_, fun q hq => ?_⟩
  · rw [hx.2.2, if_pos rfl]
  · rw [hx.2.2, if_neg hq]

/-- `MOVZ/MOVK×3` into a PVM register `X_a` sets it to `x` and keeps every other register. -/
theorem body_movConst (a : PVM.RegIdx) (u : UInt64) (φ : PVM.Regs) :
    BodyOK (movConst (regMap a) u.toBitVec) φ (φ.set a u) := by
  intro s a0 hasm hpc herr hregs
  have hd : regMap a ≠ 31#5 := regMap_ne_31 a
  have hl : (movConst (regMap a) u.toBitVec).length = 4 := rfl
  have h0 : read_pc s = a0 + BitVec.ofNat 64 (4 * 0) := by simp [hpc]
  obtain ⟨S1, P1, G1, K1⟩ := (Straight.zero hpc).write hasm (by rw [hl]; omega) herr h0
    (by simpa [movConst] using regWrite_movz s (regMap a) hd 0 (u.toBitVec.extractLsb' 0 16))
  obtain ⟨S2, P2, G2, K2⟩ := S1.write hasm (by rw [hl]; omega) herr P1
    (by simpa [movConst] using regWrite_movk (stepi s) (regMap a) hd 1 (u.toBitVec.extractLsb' 16 16))
  obtain ⟨S3, P3, G3, K3⟩ := S2.write hasm (by rw [hl]; omega) herr P2
    (by simpa [movConst] using
      regWrite_movk (stepi (stepi s)) (regMap a) hd 2 (u.toBitVec.extractLsb' 32 16))
  obtain ⟨S4, P4, G4, K4⟩ := S3.write hasm (by rw [hl]; omega) herr P3
    (by simpa [movConst] using
      regWrite_movk (stepi (stepi (stepi s))) (regMap a) hd 3 (u.toBitVec.extractLsb' 48 16))
  rw [hl, S4.1]
  refine ⟨S4, P4, fun k => ?_, fun r hr => ?_⟩
  · show read_gpr 64 (regMap k) _ = _
    rw [Spec.Pvm.regs_get_set]
    by_cases hk : k = a
    · subst hk; rw [G4, G3, G2, G1, partInstall4]; simp
    · have hne : regMap k ≠ regMap a := fun e => hk (regMap_injective e)
      rw [if_neg hk, K4 _ hne, K3 _ hne, K2 _ hne, K1 _ hne]; exact hregs k
  · have hne : r ≠ regMap a := regMap_ne_of_ge (by omega) |> fun h e => h e.symm
    rw [K4 _ hne, K3 _ hne, K2 _ hne, K1 _ hne]

/-- The template theorem for `load_imm` and `load_imm_64`: `φ_A := ν_X`. -/
theorem loadImm_template {B : Backend} {L : Layout} {P : PVM.Program} {i : Nat} {c : Ctx}
    (a : PVM.RegIdx) (x : UInt64)
    (hins : c.ins = .regImm .loadImm a x ∨ c.ins = .regExtImm .loadImm64 a x)
    (hctx : CtxFor L (B.panicStub L) P i c) {s : ArmState} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} (hasm : AsmAt s (L.entryL i) (emitAlu c))
    (hat : AtPvm target L s i gas true φ μ)
    (hexit : ∀ k, k < (emitAlu c).length → L.entryL i + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hcont : c.term = false →
      c.contAddr = L.entryL i + BitVec.ofNat 64 (4 * (emitAlu c).length)) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ InstrPost target L P i gas φ μ (target.isa.run n s) := by
  have hemit : emitAlu c = movConst (regMap a) x.toBitVec := by
    rcases hins with h | h <;> simp only [emitAlu, h, aluBody]
  have hbody : BodyOK (movConst (regMap a) x.toBitVec) φ (φ.set a (UInt64.ofNat x.toNat)) := by
    simpa using body_movConst a x φ
  rw [hemit] at hasm hexit hcont
  rcases hins with h | h
  · have hdec : P.decode i = some (.regImm .loadImm a x) := h ▸ hctx.2.2.1
    have hterm : c.term = false := by
      rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_loadImm P i a x hdec
    exact alu_template hctx hterm (by simp [movConst])
      (Spec.Pvm.freeStep_loadImm P i φ μ a x hdec) hbody hasm hat hexit (hcont hterm)
  · have hdec : P.decode i = some (.regExtImm .loadImm64 a x) := h ▸ hctx.2.2.1
    have hterm : c.term = false := by
      rw [hctx.2.2.2.1]; exact Spec.Pvm.isTerminator_of_decode_loadImm64 P i a x hdec
    exact alu_template hctx hterm (by simp [movConst])
      (Spec.Pvm.freeStep_loadImm64 P i φ μ a x hdec) hbody hasm hat hexit (hcont hterm)

/-- The rows covered so far. -/
def AluRows (ins : PVM.Instr) : Prop :=
  (∃ op a b d, op ∈ threeRegCovered ∧ ins = .threeReg op a b d) ∨
  (∃ op d a, op ∈ twoRegCovered ∧ ins = .twoReg op d a) ∨
  (∃ op a b x, op ∈ twoRegImmCovered ∧ ins = .twoRegImm op a b x) ∨
  (∃ a x, ins = .regImm .loadImm a x ∨ ins = .regExtImm .loadImm64 a x)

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
  rcases hrows with ⟨op, a, b, d, hop, hins⟩ | ⟨op, d, a, hop, hins⟩ | ⟨op, a, b, x, hop, hins⟩ |
    ⟨a, x, hins⟩
  rotate_right
  · exact loadImm_template a x hins hctx hasm hat hexit hcont
  rotate_right
  · obtain ⟨op', k, hm, hne, hbody⟩ := imm_template_args op hop
    exact twoRegImm_template op
      (fun pa pb x => PVM.Exec.threeRegAlu op' (Spec.Pvm.immArgs k pa.toNat pb.toNat x.toNat).1
        (Spec.Pvm.immArgs k pa.toNat pb.toNat x.toNat).2.1
        (Spec.Pvm.immArgs k pa.toNat pb.toNat x.toNat).2.2)
      (fun pa pb x => Spec.Pvm.twoRegImmAlu_immMap op op' k hm _ _ _ pb.toNat_lt_size
        x.toNat_lt_size)
      hne hbody a b x hins hctx hasm hat hexit hcont
  swap
  · simp only [twoRegCovered, List.mem_cons, List.not_mem_nil, or_false] at hop
    have go := fun hne hbody => twoReg_template op hne hbody d a hins hctx hasm hat hexit hcont
    rcases hop with rfl | rfl | rfl | rfl
    · exact go (fun _ _ => by simp [aluBody]) body_moveReg
    · exact go (fun _ _ => by simp [aluBody]) body_zeroExtend16
    · exact go (fun _ _ => by simp [aluBody]) body_signExtend8
    · exact go (fun _ _ => by simp [aluBody]) body_signExtend16
  exact threeReg_template op (fun a b d => body3_ne (regMap_src a) (regMap_src b) op hop)
    (fun a b d φ => bodyOK_of_nat (nat_body3 (regMap_src a) (regMap_src b) (regMap_lt d) op hop) rfl)
    a b d hins hctx hasm hat hexit hcont

/-- **The ALU group's assembly-level obligation** for the rows covered so far, for every
    backend. With the encoder theorem, `templateOKOn_of_asm` turns it into `TemplateOKOn`. -/
theorem alu_templateOKAsm (B : Backend) : TemplateOKAsmOn B AluRows emitAlu :=
  fun _ _ _ _ hrows hctx hexit _ _ _ _ _ hcont _ _ _ _ hasm _ hat =>
    alu_rows_template hrows hctx hasm hat hexit hcont

end Recomp.Arm64
