import RecompArm64.Templates.ControlSteps
import RecompArm64.Templates.Alu
import Spec.Recomp.Control

/-!
# Running pieces of the control templates (group 2c)

Composable facts about short runs: one step, `movConst`, the near and far jumps, and how
`Segment` composes. Kernel-only.
-/

namespace Recomp.Arm64.Control

open RecompilerCore

/-! ## One step from code -/

theorem run1_of_asm {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None) :
    target.isa.run 1 s = exec_inst x s := by
  rw [run_one]; exact step_asm hasm hpc herr

/-- One step that frames and advances the pc, as a straight run. -/
theorem frame_run {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    (hF : Frame s (exec_inst x s)) :
    Straight s a 1 (target.isa.run 1 s) := by
  have hs := run1_of_asm hasm hpc herr
  have := (Straight.zero hpc).snoc (by simp [hpc]) (show Frame s (stepi s) by
    rw [← run_one, hs]; exact hF)
  rw [run_one]; exact this

/-- One register-writing step. -/
theorem regWrite_run {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    {d : BitVec 5} {v : BitVec 64} (hx : RegWrite s (exec_inst x s) d v) :
    Straight s a 1 (target.isa.run 1 s) ∧ read_pc (target.isa.run 1 s) = a + 4#64 ∧
      ∀ q, read_gpr 64 q (target.isa.run 1 s) = if q = d then v else read_gpr 64 q s := by
  have hs := run1_of_asm hasm hpc herr
  obtain ⟨hF, hP, hG⟩ := hx
  refine ⟨frame_run hasm hpc herr hF, ?_, ?_⟩
  · rw [hs, hP, hpc]
  · rw [hs]; exact hG

/-- One flag-writing step. -/
theorem flagWrite_run {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    {p : PState} (hx : FlagWrite s (exec_inst x s) p) :
    Straight s a 1 (target.isa.run 1 s) ∧ read_pc (target.isa.run 1 s) = a + 4#64 ∧
      (∀ q, read_gpr 64 q (target.isa.run 1 s) = read_gpr 64 q s) ∧
      read_flag .N (target.isa.run 1 s) = p.n ∧ read_flag .Z (target.isa.run 1 s) = p.z ∧
      read_flag .C (target.isa.run 1 s) = p.c ∧ read_flag .V (target.isa.run 1 s) = p.v := by
  have hs := run1_of_asm hasm hpc herr
  obtain ⟨hF, hP, hG, hn, hz, hc, hv⟩ := hx
  refine ⟨frame_run hasm hpc herr hF, ?_⟩
  rw [hs]; exact ⟨by rw [hP, hpc], hG, hn, hz, hc, hv⟩

/-- A step that only sets the pc. -/
theorem pcWrite_run {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hasm : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    {p : BitVec 64} (hx : exec_inst x s = write_pc p s) :
    Straight s a 1 (target.isa.run 1 s) ∧ target.isa.run 1 s = write_pc p s := by
  have hs := run1_of_asm hasm hpc herr
  refine ⟨frame_run hasm hpc herr (hx ▸ Frame.write_pc _ _), hs.trans hx⟩

/-! ## Sequencing -/

/-- Run `m` then `n` steps of `xs ++ ys`. -/
theorem straight_seq {s : ArmState} {a : BitVec 64} {m n : Nat} {s₂ : ArmState}
    (h₁ : Straight s a m (target.isa.run m s))
    (h₂ : Straight (target.isa.run m s) (a + BitVec.ofNat 64 (4 * m)) n s₂) :
    Straight s a (m + n) s₂ := h₁.append h₂

theorem ofNat_add4 (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 (4 * m) + BitVec.ofNat 64 (4 * n) = a + BitVec.ofNat 64 (4 * (m + n)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Equal code addresses, by arithmetic mod 2^64. -/
macro "addr_eq" : tactic =>
  `(tactic| (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; all_goals omega))

theorem Straight.cast {s s' : ArmState} {a b : BitVec 64} {n : Nat} (h : Straight s a n s')
    (e : a = b) : Straight s b n s' := e ▸ h

/-! ## `movConst` -/

theorem movConst_run {s : ArmState} {a : BitVec 64} {d : BitVec 5} (hd : d ≠ 31#5) {v : BitVec 64}
    {xs : List ArmInst} (hasm : AsmAt s a (movConst d v ++ xs)) (hpc : read_pc s = a)
    (herr : read_err s = StateError.None) :
    Straight s a 4 (target.isa.run 4 s) ∧
      read_pc (target.isa.run 4 s) = a + BitVec.ofNat 64 16 ∧
      read_gpr 64 d (target.isa.run 4 s) = v ∧
      ∀ r, r ≠ d → read_gpr 64 r (target.isa.run 4 s) = read_gpr 64 r s := by
  have hmv : ∀ (s' : ArmState) (m : Nat) (x : ArmInst) (u : BitVec 64), Straight s a m s' →
      read_pc s' = a + BitVec.ofNat 64 (4 * m) → m < (movConst d v ++ xs).length →
      (movConst d v ++ xs)[m]? = some x →
      exec_inst x s' = write_pc (read_pc s' + 4#64) (write_gpr 64 d u s') →
      Straight s a (m + 1) (stepi s') ∧
        read_pc (stepi s') = a + BitVec.ofNat 64 (4 * (m + 1)) ∧
        read_gpr 64 d (stepi s') = u ∧
        ∀ r, r ≠ d → read_gpr 64 r (stepi s') = read_gpr 64 r s' := by
    intro s' m x u h hp hm hx he
    have hxm : (movConst d v ++ xs)[m] = x := by
      rw [List.getElem?_eq_some_iff] at hx; obtain ⟨_, hx⟩ := hx; exact hx
    have hs := (h.next hasm hm herr hp).trans (hxm ▸ he)
    refine ⟨h.snoc hp (hs ▸ frame_pc_gpr _ _ _), ?_, ?_, fun r hr => ?_⟩
    · rw [hs, read_pc_write_pc, hp, pc4]
    · rw [hs, read_gpr_write_pc, read_gpr_write_gpr]; simp
    · rw [hs, read_gpr_write_pc, read_gpr_write_gpr, if_neg hr]
  have hpc0 : read_pc s = a + BitVec.ofNat 64 (4 * 0) := by simp [hpc]
  obtain ⟨S1, p1, g1, k1⟩ := hmv s 0 _ _ (Straight.zero hpc) hpc0 (by simp [movConst]) (by simp [movConst])
    (exec_movz s d hd 0 (v.extractLsb' 0 16))
  obtain ⟨S2, p2, g2, k2⟩ := hmv _ 1 _ _ S1 p1 (by simp [movConst]) (by simp [movConst])
    (exec_movk _ d hd 1 (v.extractLsb' 16 16))
  obtain ⟨S3, p3, g3, k3⟩ := hmv _ 2 _ _ S2 p2 (by simp [movConst]) (by simp [movConst])
    (exec_movk _ d hd 2 (v.extractLsb' 32 16))
  obtain ⟨S4, p4, g4, k4⟩ := hmv _ 3 _ _ S3 p3 (by simp [movConst]) (by simp [movConst])
    (exec_movk _ d hd 3 (v.extractLsb' 48 16))
  have e : target.isa.run 4 s = stepi (stepi (stepi (stepi s))) := rfl
  rw [e]
  refine ⟨S4, by rw [p4], ?_, fun r hr => by rw [k4 r hr, k3 r hr, k2 r hr, k1 r hr]⟩
  rw [g4, g3, g2, g1]
  exact partInstall4 v

/-! ## Jumps -/

theorem exec_adr0 (s : ArmState) (d : BitVec 5) (hd : d ≠ 31#5) :
    exec_inst (adr0 d) s = write_pc (read_pc s + 4#64) (write_gpr 64 d (read_pc s) s) := by
  simp only [adr0, exec_inst, DPI.exec_pc_rel_addressing]
  simp [write_gpr_zr, hd]

/-- Both ends of a near jump are 4-aligned code addresses of a code of at most 2^20 bytes. -/
def NearOK (cb x y : BitVec 64) : Prop :=
  (x - cb).toNat < 2 ^ 20 ∧ (y - cb).toNat < 2 ^ 20 ∧ (x - cb).toNat % 4 = 0 ∧ (y - cb).toNat % 4 = 0

theorem jumpTo_run {near : Bool} {cb here t : BitVec 64} {s : ArmState} {xs : List ArmInst}
    (hasm : AsmAt s here (jumpTo near here t ++ xs)) (hpc : read_pc s = here)
    (herr : read_err s = StateError.None) (hnear : near = true → NearOK cb here t) :
    Straight s here (jumpTo near here t).length (target.isa.run (jumpTo near here t).length s) ∧
      read_pc (target.isa.run (jumpTo near here t).length s) = t ∧
      ∀ r, r ≠ X 16 → r ≠ X 17 →
        read_gpr 64 r (target.isa.run (jumpTo near here t).length s) = read_gpr 64 r s := by
  cases near with
  | true =>
    obtain ⟨h1, h2, h3, h4⟩ := hnear rfl
    simp only [jumpTo, ite_true, List.length_singleton, List.singleton_append] at hasm ⊢
    obtain ⟨S, e⟩ := pcWrite_run hasm hpc herr (exec_bImm s _)
    refine ⟨S, ?_, fun r _ _ => ?_⟩
    · rw [e, read_pc_write_pc, hpc]; exact bField_ok cb here t h1 h2 h3 h4
    · rw [e, read_gpr_write_pc]
  | false =>
    simp only [jumpTo, Bool.false_eq_true, ite_false, jumpFar, List.append_assoc,
      List.cons_append, List.nil_append] at hasm ⊢
    have h16 : X 16 ≠ 31#5 := by decide
    have h17 : X 17 ≠ 31#5 := by decide
    have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun h => h.2.2.trans herr
    -- ADR X16, #0
    have hR1 : RegWrite s (exec_inst (adr0 (X 16)) s) (X 16) (read_pc s) := by
      rw [exec_adr0 _ _ h16]
      have := regWrite_gpr_pc s (X 16) (read_pc s)
      rwa [read_pc_write_gpr] at this
    obtain ⟨S1, p1, g1⟩ := regWrite_run hasm hpc herr hR1
    -- movConst X17, t − here
    have hasm2 := AsmAt.of_frame S1.frame hasm.tail
    obtain ⟨S2, p2, g2, k2⟩ := movConst_run h17 hasm2 p1 (herr' S1.frame)
    -- ADD X16, X16, X17
    have hasm3 := AsmAt.of_frame S2.frame hasm2.append_right
    have hl : BitVec.ofNat 64 (4 * (movConst (X 17) (t - here)).length) = BitVec.ofNat 64 16 := by
      simp [movConst]
    rw [hl] at hasm3
    have hF2 : Frame s (target.isa.run 4 (target.isa.run 1 s)) := S1.frame.trans S2.frame
    obtain ⟨S3, p3, g3⟩ := regWrite_run hasm3 p2 (herr' hF2)
      (by rw [exec_addReg _ _ _ _ h16 h16 h17]; exact regWrite_regStep _ _ _)
    -- BR X16
    have hasm4 := AsmAt.of_frame S3.frame hasm3.tail
    have hF3 := hF2.trans S3.frame
    obtain ⟨S4, e4⟩ := pcWrite_run hasm4 p3 (herr' hF3) (exec_brReg _ (X 16))
    have hx16 : read_gpr 64 (X 16) (target.isa.run 4 (target.isa.run 1 s)) = here := by
      rw [k2 _ (by decide), g1]; simp [hpc]
    have hrun : target.isa.run (1 + (movConst (X 17) (t - here)).length + 1 + 1) s =
        target.isa.run 1 (target.isa.run 1 (target.isa.run 4 (target.isa.run 1 s))) := by
      simp only [movConst, List.length_cons, List.length_nil]
      rw [show 1 + (0 + 1 + 1 + 1 + 1) + 1 + 1 = 1 + 4 + 1 + 1 by rfl, run_add, run_add, run_add]
    have hlen : (adr0 (X 16) :: (movConst (X 17) (t - here) ++
        [addReg (X 16) (X 16) (X 17), brReg (X 16)])).length =
        1 + (movConst (X 17) (t - here)).length + 1 + 1 := by simp; omega
    rw [hlen, hrun]
    refine ⟨?_, ?_, fun r h6 h7 => ?_⟩
    · have A := Straight.append (Straight.append (Straight.append S1
        (Straight.cast S2 (by addr_eq))) (Straight.cast S3 (by addr_eq))) (Straight.cast S4 (by addr_eq))
      simpa [movConst] using A
    · rw [e4, read_pc_write_pc, g3]
      simp only [ite_true]
      rw [hx16, g2, BitVec.add_comm, BitVec.sub_add_cancel]
    · rw [e4, read_gpr_write_pc, g3, if_neg h6, k2 r h7, g1, if_neg h6]

/-! ## Segments -/

theorem seg_of_straight {L : Layout} {s s' : ArmState} {a : BitVec 64} {m : Nat}
    (h : Straight s a m s') (hx : ∀ k, k < m → a + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    Segment target L s m :=
  ⟨fun k hk => by
      show read_pc _ ≠ _
      rw [(h.2 k (Nat.le_of_lt hk)).2 hk]; exact hx k hk,
    fun k hk a _ => (h.2 k hk).1.2.1 a⟩

theorem seg_append {L : Layout} {s : ArmState} {m₁ m₂ : Nat} (h₁ : Segment target L s m₁)
    (h₂ : Segment target L (target.isa.run m₁ s) m₂) : Segment target L s (m₁ + m₂) := by
  refine ⟨fun k hk => ?_, fun k hk a ha => ?_⟩
  · rcases Nat.lt_or_ge k m₁ with h | h
    · exact h₁.1 k h
    · obtain ⟨j, rfl⟩ : ∃ j, k = m₁ + j := ⟨k - m₁, by omega⟩
      rw [run_add]; exact h₂.1 j (by omega)
  · rcases Nat.lt_or_ge k m₁ with h | h
    · exact h₁.2 k (by omega) a ha
    · obtain ⟨j, rfl⟩ : ∃ j, k = m₁ + j := ⟨k - m₁, by omega⟩
      rw [run_add]; exact (h₂.2 j (by omega) a ha).trans (h₁.2 m₁ (Nat.le_refl _) a ha)

/-! ## The invariant between steps -/

/-- Everything `AtPvm` asks except the pc: the fixed part, ϱ, φ and μ. -/
def Inv (L : Layout) (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory) : Prop :=
  Fixed target L s ∧ read_gpr 64 gasReg s = gas.toBitVec ∧ RegsRel target s φ ∧
    MemRel target L s μ

/-- The registers `Inv` reads: φ (X0–X12), ϱ, the bases and the exit register (X19–X24). -/
def Kept (r : BitVec 5) : Prop := r.toNat < 13 ∨ (19 ≤ r.toNat ∧ r.toNat ≤ 24)

theorem inv_frame {L : Layout} {s s' : ArmState} {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}
    (hi : Inv L s gas φ μ) (hF : Frame s s')
    (hk : ∀ r, Kept r → read_gpr 64 r s' = read_gpr 64 r s) : Inv L s' gas φ μ := by
  obtain ⟨hf, hg, hr, hm⟩ := hi
  refine ⟨fixed_frame hF (fun r h1 h2 => hk r (Or.inr ⟨by omega, h2⟩)) hf, ?_, fun k => ?_,
    memRel_frame hF hm⟩
  · show read_gpr 64 gasReg s' = _
    rw [hk gasReg (Or.inr ⟨by decide, by decide⟩)]; exact hg
  · show read_gpr 64 (regMap k) s' = _
    rw [hk (regMap k) (Or.inl (regMap_lt k))]; exact hr k

theorem inv_set {L : Layout} {s s' : ArmState} {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}
    (hi : Inv L s gas φ μ) (hF : Frame s s') (a : PVM.RegIdx) (x : UInt64)
    (ha : read_gpr 64 (regMap a) s' = x.toBitVec)
    (hk : ∀ r, Kept r → r ≠ regMap a → read_gpr 64 r s' = read_gpr 64 r s) :
    Inv L s' gas (φ.set a x) μ := by
  obtain ⟨hf, hg, hr, hm⟩ := hi
  refine ⟨fixed_frame hF (fun r h1 h2 => hk r (Or.inr ⟨by omega, h2⟩)
      (fun e => by have := regMap_lt a; rw [← e] at this; omega)) hf, ?_, fun k => ?_,
    memRel_frame hF hm⟩
  · show read_gpr 64 gasReg s' = _
    rw [hk gasReg (Or.inr ⟨by decide, by decide⟩) (regMap_ne_of_ge (by decide)).symm]; exact hg
  · show read_gpr 64 (regMap k) s' = _
    rw [Spec.Pvm.regs_get_set]
    by_cases h : k = a
    · subst h; simp [ha]
    · rw [if_neg h, hk (regMap k) (Or.inl (regMap_lt k)) (fun e => h (regMap_injective e))]
      exact hr k

/-! ## Reaching a destination -/

/-- `n > 0` steps from `s`, within a segment, reach pc `t`, framed, keeping every register but
    X16 and X17. -/
def Reach (L : Layout) (s : ArmState) (n : Nat) (t : BitVec 64) : Prop :=
  0 < n ∧ Segment target L s n ∧ read_pc (target.isa.run n s) = t ∧
    Frame s (target.isa.run n s) ∧
    ∀ r, r ≠ X 16 → r ≠ X 17 → read_gpr 64 r (target.isa.run n s) = read_gpr 64 r s

theorem jumpTo_length_pos (near : Bool) (here t : BitVec 64) : 0 < (jumpTo near here t).length := by
  cases near <;> simp [jumpTo, jumpFar, movConst]

theorem reach_jump {L : Layout} {near : Bool} {here t : BitVec 64} {s : ArmState}
    {xs : List ArmInst} (hasm : AsmAt s here (jumpTo near here t ++ xs)) (hpc : read_pc s = here)
    (herr : read_err s = StateError.None) (hnear : near = true → NearOK L.codeBase here t)
    (hx : ∀ k, k < (jumpTo near here t).length → here + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    Reach L s (jumpTo near here t).length t := by
  obtain ⟨S, hp, hg⟩ := jumpTo_run hasm hpc herr hnear
  exact ⟨jumpTo_length_pos _ _ _, seg_of_straight S hx, hp, S.frame, hg⟩

/-- A straight prefix of `m` steps, then a reach. -/
theorem reach_prefix {L : Layout} {s : ArmState} {a t : BitVec 64} {m n : Nat}
    (S : Straight s a m (target.isa.run m s)) (hx : ∀ k, k < m → a + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hR : Reach L (target.isa.run m s) n t) :
    0 < m + n ∧ Segment target L s (m + n) ∧ read_pc (target.isa.run (m + n) s) = t ∧
      Frame s (target.isa.run (m + n) s) ∧
      ∀ r, r ≠ X 16 → r ≠ X 17 →
        read_gpr 64 r (target.isa.run (m + n) s) = read_gpr 64 r (target.isa.run m s) := by
  obtain ⟨hn, hseg, hp, hF, hg⟩ := hR
  refine ⟨by omega, seg_append (seg_of_straight S hx) hseg, ?_, ?_, ?_⟩
  · rw [run_add]; exact hp
  · rw [run_add]; exact S.frame.trans hF
  · intro r h6 h7; rw [run_add]; exact hg r h6 h7

/-- Arriving at an entry with the invariant is `AtPvm`. -/
theorem atPvm_of {L : Layout} {s : ArmState} {j : Nat} {gas : UInt64} {ch : Bool}
    {φ : PVM.Regs} {μ : PVM.Memory} (hi : Inv L s gas φ μ) (hp : read_pc s = L.entry ch j) :
    AtPvm target L s j gas ch φ μ :=
  ⟨hi.1, hp, hi.2.1, hi.2.2.1, hi.2.2.2⟩

/-- Arriving at the panic stub with the invariant panics. -/
theorem panic_of {L : Layout} {p : BitVec 64} {s : ArmState} {n : Nat} {gas : UInt64}
    {φ : PVM.Regs} {μ : PVM.Memory} (hP : PanicOK L p) (hn : 0 < n) (hseg : Segment target L s n)
    (hp : read_pc (target.isa.run n s) = p) (hi : Inv L (target.isa.run n s) gas φ μ) :
    ∃ n', 0 < n' ∧ Segment target L s n' ∧
      AtExit target L (target.isa.run n' s) ⟨.panic, 0, gas, false, φ, μ⟩ := by
  obtain ⟨hf, hg, hr, hm⟩ := hi
  obtain ⟨m, hm0, hseg', hat⟩ := hP _ gas φ μ hp hf hr hm hg
  exact ⟨n + m, by omega, seg_append hseg hseg', by rw [run_add]; exact hat⟩

/-- Arriving at the exit stub with the invariant and the arguments exits. -/
theorem exit_of {L : Layout} {e : BitVec 64} {s : ArmState} {n : Nat} {r : PVM.Result}
    (hE : ExitOK L e) (hn : 0 < n) (hseg : Segment target L s n)
    (hp : read_pc (target.isa.run n s) = e) (hi : Inv L (target.isa.run n s) r.gas r.regs r.mem)
    (h13 : read_gpr 64 (X 13) (target.isa.run n s) = (statusWords r.status).1)
    (h14 : read_gpr 64 (X 14) (target.isa.run n s) = (statusWords r.status).2)
    (h15 : read_gpr 64 (X 15) (target.isa.run n s) = BitVec.ofNat 64 r.pc)
    (hch : r.charged = exitCharged r.status) :
    ∃ n', 0 < n' ∧ Segment target L s n' ∧ AtExit target L (target.isa.run n' s) r := by
  obtain ⟨hf, hg, hr, hm⟩ := hi
  obtain ⟨m, hm0, hseg', hat⟩ := hE _ r hp hf hr hm hg h13 h14 h15 hch
  exact ⟨n + m, by omega, seg_append hseg hseg', by rw [run_add]; exact hat⟩

/-- A code address `k` words into a template that lies inside a near code is a near end. -/
theorem nearOK_of {L : Layout} {here t : BitVec 64} {k len : Nat}
    (hsmall : L.code.length ≤ 2 ^ 20) (hin : (here - L.codeBase).toNat + 4 * len ≤ L.code.length)
    (hk : k < len) (h4 : (here - L.codeBase).toNat % 4 = 0) (ht : L.InCode t) :
    NearOK L.codeBase (here + BitVec.ofNat 64 (4 * k)) t := by
  have e : (here + BitVec.ofNat 64 (4 * k) - L.codeBase).toNat = (here - L.codeBase).toNat + 4 * k := by
    have h1 := here.isLt; have h2 := L.codeBase.isLt
    have hk' : 4 * k < 2 ^ 20 := by omega
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hin ⊢
    omega
  refine ⟨by rw [e]; omega, by have := ht.1; omega, by rw [e]; omega, ht.2⟩

/-- A straight prefix that keeps the registers, then a reach, is a reach. -/
theorem reach_cons {L : Layout} {s : ArmState} {a t : BitVec 64} {m n : Nat}
    (S : Straight s a m (target.isa.run m s)) (hx : ∀ k, k < m → a + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    (hk : ∀ r, r ≠ X 16 → r ≠ X 17 → read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s)
    (hR : Reach L (target.isa.run m s) n t) : Reach L s (m + n) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := reach_prefix S hx hR
  exact ⟨h1, h2, h3, h4, fun r a b => (h5 r a b).trans (hk r a b)⟩

/-! ## Two-way branches -/

theorem branch2_length (near : Bool) (b : BitVec 64) (cond : BitVec 4) (t e : BitVec 64) :
    (branch2 near b cond t e).length = if near then 2 else 15 := by
  cases near <;> simp [branch2, jumpFar, movConst]

theorem branch2_reach {L : Layout} {near : Bool} {b t e : BitVec 64} {cond : BitVec 4}
    {s : ArmState} {xs : List ArmInst} (hasm : AsmAt s b (branch2 near b cond t e ++ xs))
    (hpc : read_pc s = b) (herr : read_err s = StateError.None)
    (hneg : ConditionHolds (negCond cond) s = !ConditionHolds cond s)
    (hnear : near = true → NearOK L.codeBase b t ∧ NearOK L.codeBase (b + 4#64) e)
    (hx : ∀ k, k < (branch2 near b cond t e).length → b + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∃ n, Reach L s n (if ConditionHolds cond s then t else e) := by
  have herr' : ∀ {s'}, Frame s s' → read_err s' = StateError.None := fun h => h.2.2.trans herr
  cases near with
  | true =>
    obtain ⟨⟨h1, h2, h3, h4⟩, hne⟩ := hnear rfl
    simp only [branch2, ite_true, List.cons_append, List.nil_append] at hasm hx
    obtain ⟨S, e1⟩ := pcWrite_run hasm hpc herr (exec_bCond s _ _)
    have hx0 : ∀ k, k < 1 → b + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr :=
      fun k hk => hx k (by simp; omega)
    by_cases hc : ConditionHolds cond s = true
    · refine ⟨1, by decide, seg_of_straight S hx0, ?_, S.frame, fun r _ _ => ?_⟩
      · rw [e1, read_pc_write_pc, if_pos hc, hpc, if_pos hc]
        exact condField_ok L.codeBase b t h1 h2 h3 h4
      · rw [e1, read_gpr_write_pc]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ite_false]
      have hp1 : read_pc (target.isa.run 1 s) = b + 4#64 := by
        rw [e1, read_pc_write_pc, hc, hpc]; rfl
      have hasm2 : AsmAt (target.isa.run 1 s) (b + 4#64) (jumpTo true (b + 4#64) e ++ xs) := by
        have := AsmAt.of_frame S.frame hasm.tail
        simpa [jumpTo] using this
      have hR := reach_jump hasm2 hp1 (herr' S.frame) (fun _ => hne)
        (fun k hk => by
          have := hx (1 + k) (by simp [jumpTo] at hk ⊢; omega)
          rwa [show b + BitVec.ofNat 64 (4 * (1 + k)) = b + 4#64 + BitVec.ofNat 64 (4 * k) by
            addr_eq] at this)
      exact ⟨_, reach_cons S hx0 (fun r _ _ => by rw [e1, read_gpr_write_pc]) hR⟩
  | false =>
    simp only [branch2, Bool.false_eq_true, ite_false, List.cons_append, List.append_assoc,
      List.nil_append] at hasm hx
    obtain ⟨S, e1⟩ := pcWrite_run hasm hpc herr (exec_bCond s _ _)
    have hx0 : ∀ k, k < 1 → b + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr :=
      fun k hk => hx k (by simp [jumpFar, movConst]; omega)
    have hl : (jumpFar (b + 4#64) t).length = 7 := by simp [jumpFar, movConst]
    by_cases hc : ConditionHolds cond s = true
    · -- !cond fails: fall into the first far jump, to t
      simp only [hc, ite_true]
      have hp1 : read_pc (target.isa.run 1 s) = b + 4#64 := by
        rw [e1, read_pc_write_pc, hneg, hc, hpc]; rfl
      have hasm2 : AsmAt (target.isa.run 1 s) (b + 4#64)
          (jumpTo false (b + 4#64) t ++ (jumpFar (b + 32#64) e ++ xs)) := by
        have := AsmAt.of_frame S.frame hasm.tail
        simpa [jumpTo] using this
      have hR := reach_jump hasm2 hp1 (herr' S.frame) (fun h => absurd h (by decide))
        (fun k hk => by
          have := hx (1 + k) (by simp [jumpTo, jumpFar, movConst] at hk ⊢; omega)
          rwa [show b + BitVec.ofNat 64 (4 * (1 + k)) = b + 4#64 + BitVec.ofNat 64 (4 * k) by
            addr_eq] at this)
      exact ⟨_, reach_cons S hx0 (fun r _ _ => by rw [e1, read_gpr_write_pc]) hR⟩
    · -- !cond holds: skip to the second far jump, to e
      simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ite_false]
      have hp1 : read_pc (target.isa.run 1 s) = b + 32#64 := by
        rw [e1, read_pc_write_pc, hneg, hc, hpc]
        simp only [Bool.not_false, ite_true]
        have hse : BitVec.signExtend 64 (8#19 ++ 0#2) = 32#64 := by decide
        rw [hse]
      have hasm2 : AsmAt (target.isa.run 1 s) (b + 32#64) (jumpTo false (b + 32#64) e ++ xs) := by
        have h3 := (AsmAt.of_frame S.frame hasm.tail).append_right
        rw [hl, show b + 4#64 + BitVec.ofNat 64 (4 * 7) = b + 32#64 by addr_eq] at h3
        simpa [jumpTo] using h3
      have hR := reach_jump hasm2 hp1 (herr' S.frame) (fun h => absurd h (by decide))
        (fun k hk => by
          have := hx (8 + k) (by simp [jumpTo, jumpFar, movConst] at hk ⊢; omega)
          rwa [show b + BitVec.ofNat 64 (4 * (8 + k)) = b + 32#64 + BitVec.ofNat 64 (4 * k) by
            addr_eq] at this)
      exact ⟨_, reach_cons S hx0 (fun r _ _ => by rw [e1, read_gpr_write_pc]) hR⟩

end Recomp.Arm64.Control
