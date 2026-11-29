import RecompArm64.Target

/-!
# One LNSym step, and what it leaves alone

Shared by every ARM64 template group. Kernel-only: the LNSym lemmas used here
(`r_of_w_same`, `r_of_w_different`, `fetch_inst_of_w`, `read_mem_of_w`) are proved by unfolding
and `simp`; none of the `bv_decide` lemmas listed in the fork's PVM-NOTES.md is used.
-/

namespace Recomp.Arm64

/-- `stepi` of an error-free state whose fetched word decodes to `x` executes `x`. -/
theorem stepi_of_decode {s : ArmState} {w : BitVec 32} {x : ArmInst}
    (herr : read_err s = StateError.None) (hf : fetch_inst (read_pc s) s = some w)
    (hd : decode_raw_inst w = some x) : stepi s = exec_inst x s := by
  unfold stepi
  rw [herr]
  simp only [hf, hd]

/-! ## Frames

`Frame s s'`: same program map, same memory, same error field. Every template step that does
not store satisfies it; it is what `Segment` and `Fixed` need beyond the registers. -/

def Frame (s s' : ArmState) : Prop :=
  (∀ a, fetch_inst a s' = fetch_inst a s) ∧ (∀ a, read_mem a s' = read_mem a s) ∧
    read_err s' = read_err s

theorem Frame.refl (s : ArmState) : Frame s s := ⟨fun _ => rfl, fun _ => rfl, rfl⟩

theorem Frame.trans {s₁ s₂ s₃ : ArmState} (h₁ : Frame s₁ s₂) (h₂ : Frame s₂ s₃) : Frame s₁ s₃ :=
  ⟨fun a => (h₂.1 a).trans (h₁.1 a), fun a => (h₂.2.1 a).trans (h₁.2.1 a),
    h₂.2.2.trans h₁.2.2⟩

theorem Frame.w {s : ArmState} {fld : StateField} (hfld : fld ≠ StateField.ERR)
    (v : state_value fld) : Frame s (w fld v s) :=
  ⟨fun _ => fetch_inst_of_w, fun _ => read_mem_of_w, r_of_w_different (Ne.symm hfld)⟩

theorem Frame.write_gpr (s : ArmState) (d : BitVec 5) (v : BitVec 64) :
    Frame s (write_gpr 64 d v s) := Frame.w (by simp) _

theorem Frame.write_pc (s : ArmState) (p : BitVec 64) : Frame s (write_pc p s) :=
  Frame.w (by simp) _

/-! ## Register reads through writes -/

theorem read_gpr_write_gpr (s : ArmState) (d r : BitVec 5) (v : BitVec 64) :
    read_gpr 64 r (write_gpr 64 d v s) = if r = d then v else read_gpr 64 r s := by
  by_cases h : r = d
  · subst h; simp only [read_gpr, write_gpr, r_of_w_same, BitVec.setWidth_eq, if_true]
  · simp only [read_gpr, write_gpr, BitVec.setWidth_eq, h, if_false]
    rw [r_of_w_different (by simp [h])]

theorem read_gpr_write_pc (s : ArmState) (r : BitVec 5) (p : BitVec 64) :
    read_gpr 64 r (write_pc p s) = read_gpr 64 r s := by
  simp only [read_gpr, write_pc]
  rw [r_of_w_different (by simp)]

theorem read_pc_write_gpr (s : ArmState) (d : BitVec 5) (v : BitVec 64) :
    read_pc (write_gpr 64 d v s) = read_pc s := by
  simp only [read_pc, write_gpr]
  rw [r_of_w_different (by simp)]

theorem read_pc_write_pc (s : ArmState) (p : BitVec 64) : read_pc (write_pc p s) = p := by
  simp only [read_pc, write_pc, r_of_w_same]

theorem read_err_write_gpr (s : ArmState) (d : BitVec 5) (v : BitVec 64) :
    read_err (write_gpr 64 d v s) = read_err s := (Frame.write_gpr s d v).2.2

theorem read_err_write_pc (s : ArmState) (p : BitVec 64) :
    read_err (write_pc p s) = read_err s := (Frame.write_pc s p).2.2

/-! ## The register-writing step

Most ALU instructions step to `regStep s d v`: write `v` to `Xd` and advance the pc by 4. -/

/-- Write `v` to `Xd`, then `pc + 4`. -/
def regStep (s : ArmState) (d : BitVec 5) (v : BitVec 64) : ArmState :=
  write_gpr 64 d v (write_pc (read_pc s + 4#64) s)

theorem regStep_frame (s : ArmState) (d : BitVec 5) (v : BitVec 64) : Frame s (regStep s d v) :=
  (Frame.write_pc _ _).trans (Frame.write_gpr _ _ _)

theorem regStep_pc (s : ArmState) (d : BitVec 5) (v : BitVec 64) :
    read_pc (regStep s d v) = read_pc s + 4#64 := by
  simp only [regStep, read_pc_write_gpr, read_pc_write_pc]

theorem regStep_gpr (s : ArmState) (d r : BitVec 5) (v : BitVec 64) :
    read_gpr 64 r (regStep s d v) = if r = d then v else read_gpr 64 r s := by
  simp only [regStep, read_gpr_write_gpr, read_gpr_write_pc]

/-! ## Steps that write one register

`RegWrite s s' r v`: `s'` is `s` with `Xr := v` and the pc advanced by 4, memory, code and
error field unchanged. Covers both write orders LNSym uses. -/

/-- One register written, pc + 4, nothing else changed. -/
def RegWrite (s s' : ArmState) (r : BitVec 5) (v : BitVec 64) : Prop :=
  Frame s s' ∧ read_pc s' = read_pc s + 4#64 ∧
    ∀ q, read_gpr 64 q s' = if q = r then v else read_gpr 64 q s

theorem regWrite_gpr_pc (s : ArmState) (r : BitVec 5) (v : BitVec 64) :
    RegWrite s (write_pc (read_pc (write_gpr 64 r v s) + 4#64) (write_gpr 64 r v s)) r v := by
  refine ⟨(Frame.write_gpr _ _ _).trans (Frame.write_pc _ _), ?_, fun q => ?_⟩
  · rw [read_pc_write_pc, read_pc_write_gpr]
  · rw [read_gpr_write_pc, read_gpr_write_gpr]

theorem regWrite_regStep (s : ArmState) (r : BitVec 5) (v : BitVec 64) :
    RegWrite s (regStep s r v) r v :=
  ⟨regStep_frame _ _ _, regStep_pc _ _ _, fun q => regStep_gpr s r q v⟩

/-! ## The program-map view of code -/

theorem CodeAt.of_frame {s s' : ArmState} (h : Frame s s') {a : BitVec 64}
    {bs : List (BitVec 8)} (hc : CodeAt s a bs) : CodeAt s' a bs :=
  ⟨hc.1, fun k hk => (h.1 _).trans (hc.2 k hk)⟩

theorem AsmAt.of_frame {s s' : ArmState} (h : Frame s s') {a : BitVec 64} {xs : List ArmInst}
    (hc : AsmAt s a xs) : AsmAt s' a xs := by
  intro k hk
  obtain ⟨w, hw, hd⟩ := hc k hk
  exact ⟨w, (h.1 _).trans hw, hd⟩

/-- The first instruction of `x :: xs`, when the pc is at `a`. -/
theorem AsmAt.head {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hc : AsmAt s a (x :: xs)) : ∃ w, fetch_inst a s = some w ∧ decode_raw_inst w = some x := by
  obtain ⟨w, hw, hd⟩ := hc 0 (by simp)
  exact ⟨w, by simpa using hw, by simpa using hd⟩

/-- The rest of `x :: xs` starts 4 bytes on. -/
theorem AsmAt.tail {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hc : AsmAt s a (x :: xs)) : AsmAt s (a + 4#64) xs := by
  intro k hk
  obtain ⟨w, hw, hd⟩ := hc (k + 1) (by simp; omega)
  refine ⟨w, ?_, by simpa using hd⟩
  rw [← hw]; congr 1
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem AsmAt.append_left {s : ArmState} {a : BitVec 64} {xs ys : List ArmInst}
    (hc : AsmAt s a (xs ++ ys)) : AsmAt s a xs := by
  intro k hk
  obtain ⟨w, hw, hd⟩ := hc k (by simp; omega)
  exact ⟨w, hw, by simpa [List.getElem_append_left hk] using hd⟩

theorem AsmAt.append_right {s : ArmState} {a : BitVec 64} {xs ys : List ArmInst}
    (hc : AsmAt s a (xs ++ ys)) : AsmAt s (a + BitVec.ofNat 64 (4 * xs.length)) ys := by
  intro k hk
  obtain ⟨w, hw, hd⟩ := hc (xs.length + k) (by simp; omega)
  refine ⟨w, ?_, by simpa using hd⟩
  rw [← hw]; congr 1
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## Runs -/

theorem run_zero (s : ArmState) : target.isa.run 0 s = s := rfl

theorem run_succ (n : Nat) (s : ArmState) :
    target.isa.run (n + 1) s = target.isa.run n (stepi s) := rfl

theorem run_add (m n : Nat) (s : ArmState) :
    target.isa.run (m + n) s = target.isa.run n (target.isa.run m s) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, run_succ, run_succ, ih]

theorem run_one (s : ArmState) : target.isa.run 1 s = stepi s := rfl

/-! ## Straight-line code

`Straight s a m s'`: from `s`, the next `m` steps run straight through `a, a + 4, …` without
storing, ending in `s'`. The pc at step `k < m` is `a + 4k`. -/

def Straight (s : ArmState) (a : BitVec 64) (m : Nat) (s' : ArmState) : Prop :=
  target.isa.run m s = s' ∧
    ∀ k, k ≤ m → Frame s (target.isa.run k s) ∧
      (k < m → read_pc (target.isa.run k s) = a + BitVec.ofNat 64 (4 * k))

theorem Straight.zero {s : ArmState} {a : BitVec 64} (hpc : read_pc s = a) : Straight s a 0 s :=
  ⟨rfl, fun k hk => by
    obtain rfl : k = 0 := by omega
    exact ⟨Frame.refl s, fun h => absurd h (by omega)⟩⟩

theorem Straight.frame {s s' : ArmState} {a : BitVec 64} {m : Nat} (h : Straight s a m s') :
    Frame s s' := h.1 ▸ (h.2 m (Nat.le_refl m)).1

/-- One more step: from `s'` at `a + 4m`, a step that frames. -/
theorem Straight.snoc {s s' : ArmState} {a : BitVec 64} {m : Nat} (h : Straight s a m s')
    (hpc : read_pc s' = a + BitVec.ofNat 64 (4 * m)) (hf : Frame s' (stepi s')) :
    Straight s a (m + 1) (stepi s') := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [run_add, h.1, run_one]
  · rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · have := h.2 k (by omega)
      exact ⟨this.1, fun _ => by
        rcases Nat.lt_or_ge k m with h' | h'
        · exact this.2 h'
        · obtain rfl : k = m := by omega
          rw [h.1]; exact hpc⟩
    · obtain rfl : k = m + 1 := by omega
      refine ⟨?_, fun h' => absurd h' (by omega)⟩
      rw [run_add, h.1, run_one]
      exact h.frame.trans hf

/-- Two straight runs compose. -/
theorem Straight.append {s s' s'' : ArmState} {a : BitVec 64} {m m' : Nat}
    (h : Straight s a m s') (h' : Straight s' (a + BitVec.ofNat 64 (4 * m)) m' s'') :
    Straight s a (m + m') s'' := by
  refine ⟨by rw [run_add, h.1, h'.1], fun k hk => ?_⟩
  rcases Nat.lt_or_ge k m with hlt | hge
  · exact ⟨(h.2 k (by omega)).1, fun _ => (h.2 k (by omega)).2 hlt⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
    have hj := h'.2 j (by omega)
    rw [run_add, h.1]
    refine ⟨h.frame.trans hj.1, fun hlt => ?_⟩
    rw [hj.2 (by omega), BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## Continuing at an address

`gotoFrom here t`: the code placed at `here` that continues at `t`. Nothing when `t = here`
(fallthrough); one `B` when the offset fits (decided by re-encoding it, so no range arithmetic is
trusted); otherwise the absolute address is built in X16 and reached with `RET X16`. -/

/-- `B` by a word offset (imm26). -/
def bImm (imm26 : BitVec 26) : ArmInst :=
  .BR (.Uncond_branch_imm { op := 0#1, imm26 := imm26 })

/-- The `B` offset field for a byte offset `δ`. -/
def bField (δ : BitVec 64) : BitVec 26 := δ.extractLsb' 2 26

/-- `δ` is reachable by one `B`: re-encoding the field gives back `δ`. -/
def bFits (δ : BitVec 64) : Bool := BitVec.signExtend 64 (bField δ ++ 0b00#2) == δ

/-- `MOVZ Xd, #imm16, LSL #(16·hw)`. -/
def movz (d : BitVec 5) (hw : BitVec 2) (imm16 : BitVec 16) : ArmInst :=
  .DPI (.Move_wide_imm { sf := 1#1, opc := 0b10#2, hw := hw, imm16 := imm16, Rd := d })

/-- `MOVK Xd, #imm16, LSL #(16·hw)`. -/
def movk (d : BitVec 5) (hw : BitVec 2) (imm16 : BitVec 16) : ArmInst :=
  .DPI (.Move_wide_imm { sf := 1#1, opc := 0b11#2, hw := hw, imm16 := imm16, Rd := d })

/-- `RET Xn` (LNSym models only `RET` among the register branches; architecturally it is `BR`
    with a return hint). -/
def retReg (n : BitVec 5) : ArmInst :=
  .BR (.Uncond_branch_reg { opc := 0b0010#4, op2 := 0b11111#5, op3 := 0#6, Rn := n, op4 := 0#5 })

/-- The 64-bit constant `v` in `Xd` (MOVZ, then three MOVK). -/
def movConst (d : BitVec 5) (v : BitVec 64) : List ArmInst :=
  [movz d 0 (v.extractLsb' 0 16), movk d 1 (v.extractLsb' 16 16), movk d 2 (v.extractLsb' 32 16),
    movk d 3 (v.extractLsb' 48 16)]

def gotoFrom (here t : BitVec 64) : List ArmInst :=
  if t = here then []
  else if bFits (t - here) then [bImm (bField (t - here))]
  else movConst (X 16) t ++ [retReg (X 16)]

/-! ## Executing the `goto` instructions -/

theorem exec_bImm (s : ArmState) (f : BitVec 26) :
    exec_inst (bImm f) s = write_pc (read_pc s + BitVec.signExtend 64 (f ++ 0b00#2)) s := by
  simp only [bImm, exec_inst, BR.exec_uncond_branch_imm, BR.Uncond_branch_imm_inst.branch_taken_pc]
  simp

theorem exec_movz (s : ArmState) (d : BitVec 5) (hd : d ≠ 31#5) (hw : BitVec 2) (v : BitVec 16) :
    exec_inst (movz d hw v) s =
      write_pc (read_pc s + 4#64) (write_gpr 64 d (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 v 0#64) s) := by
  simp only [movz, exec_inst, DPI.exec_move_wide_imm]
  simp [write_gpr_zr, hd, read_pc_write_gpr]

theorem partInstall4 (v : BitVec 64) :
    BitVec.partInstall 48 16 (v.extractLsb' 48 16) (BitVec.partInstall 32 16 (v.extractLsb' 32 16)
      (BitVec.partInstall 16 16 (v.extractLsb' 16 16) (BitVec.partInstall 0 16 (v.extractLsb' 0 16) 0#64))) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_zero]
  have : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ 48 ≤ i := by omega
  rcases this with h | h | h | h
  · simp [hi, h, show i < 32 by omega, show i < 48 by omega]
  · simp [hi, show ¬ i < 16 by omega, show i - 16 < 16 by omega, show i < 32 by omega,
      show i < 48 by omega, show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega]
  · simp [hi, show ¬ i < 16 by omega, show ¬ i - 16 < 16 by omega, show ¬ i < 32 by omega,
      show i - 32 < 16 by omega, show i < 48 by omega, show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega]
  · simp [hi, show ¬ i < 16 by omega, show ¬ i - 16 < 16 by omega, show ¬ i < 32 by omega,
      show ¬ i - 32 < 16 by omega, show ¬ i < 48 by omega, show i - 48 < 16 by omega,
      show 48 + (i - 48) = i by omega, show i - 48 < 64 by omega]

theorem exec_movk (s : ArmState) (d : BitVec 5) (hd : d ≠ 31#5) (hw : BitVec 2) (v : BitVec 16) :
    exec_inst (movk d hw v) s =
      write_pc (read_pc s + 4#64)
        (write_gpr 64 d (BitVec.partInstall (hw ++ 0b0000#4).toNat 16 v (read_gpr 64 d s)) s) := by
  simp only [movk, exec_inst, DPI.exec_move_wide_imm]
  simp [write_gpr_zr, read_gpr_zr, hd, read_pc_write_gpr]

theorem exec_retReg (s : ArmState) (n : BitVec 5) :
    exec_inst (retReg n) s = write_pc (read_gpr 64 n s) s := by
  simp only [retReg, exec_inst, BR.exec_uncond_branch_reg]
  simp

theorem step_asm {s : ArmState} {a : BitVec 64} {x : ArmInst} {xs : List ArmInst}
    (hc : AsmAt s a (x :: xs)) (hpc : read_pc s = a) (herr : read_err s = StateError.None) :
    stepi s = exec_inst x s := by
  obtain ⟨w, hw, hd⟩ := hc.head
  exact stepi_of_decode herr (hpc ▸ hw) hd

theorem pc4 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (4 * k) + 4#64 = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem frame_pc_gpr {s : ArmState} (p : BitVec 64) (d : BitVec 5) (v : BitVec 64) :
    Frame s (write_pc p (write_gpr 64 d v s)) :=
  (Frame.write_gpr _ _ _).trans (Frame.write_pc _ _)

/-- The step after a straight run of `m` instructions of `xs` executes `xs[m]`. -/
theorem Straight.next {s s' : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Straight s a m s') (hasm : AsmAt s a xs) (hm : m < xs.length)
    (herr : read_err s = StateError.None) (hpc : read_pc s' = a + BitVec.ofNat 64 (4 * m)) :
    stepi s' = exec_inst xs[m] s' := by
  obtain ⟨w, hw, hd⟩ := hasm m hm
  refine stepi_of_decode (h.frame.2.2.trans herr) ?_ hd
  rw [hpc, h.frame.1]; exact hw

/-- A `MOVZ`/`MOVK` into `X16` extends a straight run. -/
theorem Straight.mov {s s' : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Straight s a m s') (hasm : AsmAt s a xs) (hm : m < xs.length)
    (herr : read_err s = StateError.None) (hpc : read_pc s' = a + BitVec.ofNat 64 (4 * m))
    (v : BitVec 64)
    (hx : exec_inst xs[m] s' = write_pc (read_pc s' + 4#64) (write_gpr 64 (X 16) v s')) :
    Straight s a (m + 1) (stepi s') ∧
      read_pc (stepi s') = a + BitVec.ofNat 64 (4 * (m + 1)) ∧
      read_gpr 64 (X 16) (stepi s') = v ∧
      ∀ r, r ≠ X 16 → read_gpr 64 r (stepi s') = read_gpr 64 r s' := by
  have hs := (h.next hasm hm herr hpc).trans hx
  refine ⟨h.snoc hpc (hs ▸ frame_pc_gpr _ _ _), ?_, ?_, fun r hr => ?_⟩
  · rw [hs, read_pc_write_pc, hpc, pc4]
  · rw [hs, read_gpr_write_pc, read_gpr_write_gpr]; simp
  · rw [hs, read_gpr_write_pc, read_gpr_write_gpr, if_neg hr]

theorem goto_long (s : ArmState) (here t : BitVec 64) (hpc : read_pc s = here)
    (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (movConst (X 16) t ++ [retReg (X 16)])) :
    Straight s here 5 (target.isa.run 5 s) ∧ read_pc (target.isa.run 5 s) = t ∧
      ∀ r, r ≠ X 16 → read_gpr 64 r (target.isa.run 5 s) = read_gpr 64 r s := by
  have h16 : X 16 ≠ 31#5 := by decide
  have hpc0 : read_pc s = here + BitVec.ofNat 64 (4 * 0) := by simp [hpc]
  obtain ⟨S1, p1, g1, k1⟩ := (Straight.zero hpc).mov hasm (by simp [movConst]) herr hpc0 _
    (by simpa [movConst] using exec_movz s (X 16) h16 0 (t.extractLsb' 0 16))
  obtain ⟨S2, p2, g2, k2⟩ := S1.mov hasm (by simp [movConst]) herr p1 _
    (by simpa [movConst] using exec_movk (stepi s) (X 16) h16 1 (t.extractLsb' 16 16))
  obtain ⟨S3, p3, g3, k3⟩ := S2.mov hasm (by simp [movConst]) herr p2 _
    (by simpa [movConst] using exec_movk _ (X 16) h16 2 (t.extractLsb' 32 16))
  obtain ⟨S4, p4, g4, k4⟩ := S3.mov hasm (by simp [movConst]) herr p3 _
    (by simpa [movConst] using exec_movk _ (X 16) h16 3 (t.extractLsb' 48 16))
  have hs5 := (S4.next hasm (by simp [movConst]) herr p4).trans
    (by simpa [movConst] using exec_retReg _ (X 16))
  have hv : read_gpr 64 (X 16) (stepi (stepi (stepi (stepi s)))) = t := by
    rw [g4, g3, g2, g1]
    exact partInstall4 t
  have hpc5 : read_pc (target.isa.run 5 s) = t := by
    show read_pc (stepi (stepi (stepi (stepi (stepi s))))) = t
    rw [hs5, read_pc_write_pc, hv]
  refine ⟨?_, hpc5, fun r hr => ?_⟩
  · have := S4.snoc p4 (hs5 ▸ Frame.write_pc _ _)
    exact this
  · show read_gpr 64 r (stepi (stepi (stepi (stepi (stepi s))))) = _
    rw [hs5, read_gpr_write_pc, k4 r hr, k3 r hr, k2 r hr, k1 r hr]

theorem goto_ok (s : ArmState) (here t : BitVec 64) (hpc : read_pc s = here)
    (herr : read_err s = StateError.None) (hasm : AsmAt s here (gotoFrom here t)) :
    Straight s here (gotoFrom here t).length (target.isa.run (gotoFrom here t).length s) ∧
      read_pc (target.isa.run (gotoFrom here t).length s) = t ∧
      ∀ r, r ≠ X 16 → read_gpr 64 r (target.isa.run (gotoFrom here t).length s) =
        read_gpr 64 r s := by
  unfold gotoFrom at hasm ⊢
  by_cases h0 : t = here
  · simp only [h0, ite_true, List.length_nil]
    exact ⟨Straight.zero hpc, hpc, fun _ _ => rfl⟩
  simp only [h0, ite_false] at hasm ⊢
  by_cases h1 : bFits (t - here)
  · simp only [h1, ite_true, List.length_singleton] at hasm ⊢
    have hs : stepi s = write_pc (read_pc s + BitVec.signExtend 64 (bField (t - here) ++ 0b00#2)) s := by
      rw [step_asm hasm hpc herr, exec_bImm]
    have hfit : BitVec.signExtend 64 (bField (t - here) ++ 0b00#2) = t - here := by
      simpa [bFits] using h1
    rw [run_one, hs, hfit, hpc]
    refine ⟨?_, ?_, fun r _ => read_gpr_write_pc _ _ _⟩
    · have := (Straight.zero hpc).snoc (by simp [hpc]) (hs ▸ Frame.write_pc s _)
      rw [hs, hfit, hpc] at this; exact this
    · rw [read_pc_write_pc, BitVec.add_comm]; exact BitVec.sub_add_cancel t here
  · simp only [h1] at hasm ⊢
    simpa [movConst] using goto_long s here t hpc herr hasm



end Recomp.Arm64
