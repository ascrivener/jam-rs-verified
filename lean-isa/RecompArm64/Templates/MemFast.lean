import RecompArm64.Templates.Mem
import RecompArm64.Templates.Alu

/-!
# The memory template's proof (group 2b), part 1: tracking a straight run

`Track s₀ a m s`: from `s₀` at `a`, `m` steps ran straight through `a, a + 4, …` without storing,
ended in `s` at `a + 4m`, and changed no register outside the scratch range X13–X15.
-/

namespace Recomp.Arm64.Mem

open RecompilerCore Spec.Recomp

structure Track (s₀ : ArmState) (a : BitVec 64) (m : Nat) (s : ArmState) : Prop where
  straight : Straight s₀ a m s
  pc : read_pc s = a + BitVec.ofNat 64 (4 * m)
  keep : KeepsNonScratch s₀ s

theorem Track.start {s : ArmState} {a : BitVec 64} (hpc : read_pc s = a) : Track s a 0 s :=
  ⟨Straight.zero hpc, by simp [hpc], fun _ _ => rfl⟩

theorem Track.run {s₀ s : ArmState} {a : BitVec 64} {m : Nat} (h : Track s₀ a m s) :
    target.isa.run m s₀ = s := h.straight.1

theorem Track.err {s₀ s : ArmState} {a : BitVec 64} {m : Nat} (h : Track s₀ a m s) :
    read_err s = read_err s₀ := h.straight.frame.2.2

/-- A scratch write extends a tracked run. -/
theorem Track.scratch {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Track s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None) {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 16)
    {v : BitVec 64} (hx : RegWrite s (exec_inst xs[m] s) r v) :
    Track s₀ a (m + 1) (stepi s) ∧ read_gpr 64 r (stepi s) = v ∧
      ∀ q, q ≠ r → read_gpr 64 q (stepi s) = read_gpr 64 q s := by
  obtain ⟨S, P, K, G, O⟩ := h.straight.scratch hasm hm herr h.pc h.keep hr hx
  exact ⟨⟨S, P, K⟩, G, O⟩

/-- A flag write extends a tracked run. -/
theorem Track.flag {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Track s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None) {p : PState}
    (hx : FlagWrite s (exec_inst xs[m] s) p) :
    Track s₀ a (m + 1) (stepi s) ∧ (∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s) ∧
      FlagWrite s (stepi s) p := by
  obtain ⟨S, P, G, F⟩ := h.straight.flag hasm hm herr h.pc hx
  exact ⟨⟨S, P, fun q hq => (G q).trans (h.keep q hq)⟩, G, F⟩

/-- A step that only moves the pc. Taken to `t`: the run is straight up to it and ends at `t`.
    Not taken (`t = pc + 4`): the run is tracked one further. -/
theorem Track.jump {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Track s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None) {t : BitVec 64}
    (hx : exec_inst xs[m] s = write_pc t s) :
    Straight s₀ a (m + 1) (stepi s) ∧ read_pc (stepi s) = t ∧
      (∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s) ∧ Frame s (stepi s) := by
  have hs := (h.straight.next hasm hm (herr) h.pc).trans hx
  have hF : Frame s (stepi s) := hs ▸ Frame.write_pc _ _
  refine ⟨h.straight.snoc h.pc hF, by rw [hs, read_pc_write_pc], fun q => ?_, hF⟩
  rw [hs, read_gpr_write_pc]

theorem Track.fall {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Track s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None)
    (hx : exec_inst xs[m] s = write_pc (read_pc s + 4#64) s) :
    Track s₀ a (m + 1) (stepi s) ∧ (∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s) := by
  obtain ⟨S, P, G, -⟩ := h.jump hasm hm herr hx
  exact ⟨⟨S, by rw [P, h.pc, pc4], fun q hq => (G q).trans (h.keep q hq)⟩, G⟩

/-! ## Constants -/

theorem partInstall_lo (v : BitVec 64) :
    BitVec.partInstall 16 16 (chunk v 1) (BitVec.partInstall 0 16 (chunk v 0) 0#64) =
      (v.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [chunk, BitVec.partInstall, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  have : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ 32 ≤ i := by omega
  rcases this with h | h | h
  · simp [hi, h, show i < 32 by omega]
  · simp [hi, show ¬ i < 16 by omega, show i - 16 < 16 by omega, show i < 32 by omega,
      show 16 + (i - 16) = i by omega, show i - 16 < 64 by omega]
  · simp [hi, show ¬ i < 16 by omega, show ¬ i - 16 < 16 by omega, show ¬ i < 32 by omega,
      Nat.testBit_mod_two_pow]

theorem scratch_ne_31 {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 16) : r ≠ 31#5 := by
  intro e; subst e; simp at hr

/-- `MOVZ Xr, #v[0:16]; MOVK Xr, #v[16:32], LSL 16` into a scratch register at position `m`. -/
theorem Track.lo32 {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : Track s₀ a m s) (hasm : AsmAt s₀ a xs) (herr : read_err s₀ = StateError.None)
    {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 16) (v : BitVec 64)
    (hm : m + 1 < xs.length) (h0 : xs[m] = movz r 0 (chunk v 0))
    (h1 : xs[m + 1] = movk r 1 (chunk v 1)) :
    Track s₀ a (m + 2) (stepi (stepi s)) ∧
      read_gpr 64 r (stepi (stepi s)) = (v.setWidth 32).setWidth 64 ∧
      ∀ q, q ≠ r → read_gpr 64 q (stepi (stepi s)) = read_gpr 64 q s := by
  have hr31 := scratch_ne_31 hr
  obtain ⟨T1, G1, O1⟩ := h.scratch hasm (by omega) herr hr (v := BitVec.partInstall 0 16 (chunk v 0) 0#64)
    (by rw [h0, exec_movz _ _ hr31]; exact regWrite_gpr_pc _ _ _ |> fun x => by
          simpa [read_pc_write_gpr] using x)
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm hm herr hr
    (v := BitVec.partInstall 16 16 (chunk v 1) (BitVec.partInstall 0 16 (chunk v 0) 0#64))
    (by rw [h1, exec_movk _ _ hr31, G1]; exact regWrite_gpr_pc _ _ _ |> fun x => by
          simpa [read_pc_write_gpr] using x)
  exact ⟨T2, G2.trans (partInstall_lo v), fun q hq => (O2 q hq).trans (O1 q hq)⟩

theorem Track.frame {s₀ s : ArmState} {a : BitVec 64} {m : Nat} (h : Track s₀ a m s) :
    Frame s₀ s := h.straight.frame

/-- Two tracked runs compose. -/
theorem Track.append {s₀ s s' : ArmState} {a : BitVec 64} {m m' : Nat} (h : Track s₀ a m s)
    (h' : Track s (a + BitVec.ofNat 64 (4 * m)) m' s') : Track s₀ a (m + m') s' := by
  refine ⟨h.straight.append h'.straight, ?_, fun q hq => (h'.keep q hq).trans (h.keep q hq)⟩
  rw [h'.pc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem hw_shift (hw : BitVec 2) : (hw ++ 0b0000#4).toNat = 16 * hw.toNat := by
  rw [BitVec.toNat_append]; simp [Nat.shiftLeft_eq]; omega

theorem regWrite_movz (s : ArmState) {r : BitVec 5} (hr : r ≠ 31#5) (hw : BitVec 2) (v : BitVec 16) :
    RegWrite s (exec_inst (movz r hw v) s) r (BitVec.partInstall (16 * hw.toNat) 16 v 0#64) := by
  rw [exec_movz _ _ hr, hw_shift]
  have := regWrite_gpr_pc s r (BitVec.partInstall (16 * hw.toNat) 16 v 0#64)
  rwa [read_pc_write_gpr] at this

theorem regWrite_movk (s : ArmState) {r : BitVec 5} (hr : r ≠ 31#5) (hw : BitVec 2) (v : BitVec 16) :
    RegWrite s (exec_inst (movk r hw v) s) r
      (BitVec.partInstall (16 * hw.toNat) 16 v (read_gpr 64 r s)) := by
  rw [exec_movk _ _ hr, hw_shift]
  have := regWrite_gpr_pc s r (BitVec.partInstall (16 * hw.toNat) 16 v (read_gpr 64 r s))
  rwa [read_pc_write_gpr] at this

/-- A 64-bit constant into a scratch register (`movConst`, four steps). -/
theorem const_block {s : ArmState} {a : BitVec 64} {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 16)
    (v : BitVec 64) (hpc : read_pc s = a) (herr : read_err s = StateError.None)
    (hasm : AsmAt s a (movConst r v)) :
    Track s a 4 (target.isa.run 4 s) ∧ read_gpr 64 r (target.isa.run 4 s) = v ∧
      ∀ q, q ≠ r → read_gpr 64 q (target.isa.run 4 s) = read_gpr 64 q s := by
  have hr31 := scratch_ne_31 hr
  have hl : (movConst r v).length = 4 := rfl
  obtain ⟨T1, G1, O1⟩ := (Track.start hpc).scratch hasm (by rw [hl]; omega) herr hr
    (regWrite_movz s hr31 0 (v.extractLsb' 0 16))
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by rw [hl]; omega) herr hr
    (regWrite_movk (stepi s) hr31 1 (v.extractLsb' 16 16))
  obtain ⟨T3, G3, O3⟩ := T2.scratch hasm (by rw [hl]; omega) herr hr
    (regWrite_movk (stepi (stepi s)) hr31 2 (v.extractLsb' 32 16))
  obtain ⟨T4, G4, O4⟩ := T3.scratch hasm (by rw [hl]; omega) herr hr
    (regWrite_movk (stepi (stepi (stepi s))) hr31 3 (v.extractLsb' 48 16))
  have hrun : target.isa.run 4 s = stepi (stepi (stepi (stepi s))) := rfl
  rw [hrun]
  refine ⟨T4, ?_, fun q hq => by rw [O4 q hq, O3 q hq, O2 q hq, O1 q hq]⟩
  rw [G4, G3, G2, G1]
  exact partInstall4 v

/-! ## Block 1: the value (immediate stores) and the address -/

theorem read_gpr32 (s : ArmState) (r : BitVec 5) :
    read_gpr 32 r s = (read_gpr 64 r s).setWidth 32 := by
  simp [read_gpr]

theorem addr_none_val (off : UInt64) :
    (off.toBitVec.setWidth 32).setWidth 64 = BitVec.ofNat 64 (off.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq; simp 

theorem addr_some_val (x off : UInt64) :
    ((x.toBitVec).setWidth 32 + ((off.toBitVec.setWidth 32).setWidth 64).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 ((x.toNat + off.toNat) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-- The prefix: X15 := v for an immediate store, then X13 := a = (φ_base + off) mod 2^32. -/
theorem addr_block (acc : Acc) {s : ArmState} {a : BitVec 64} (hpc : read_pc s = a)
    (herr : read_err s = StateError.None) (hasm : AsmAt s a (valCode acc ++ addrCode acc))
    {φ : PVM.Regs} (hregs : RegsRel target s φ) :
    Track s a (preLen acc) (target.isa.run (preLen acc) s) ∧
      read_gpr 64 (X 13) (target.isa.run (preLen acc) s) = BitVec.ofNat 64 (acc.addr φ % 2 ^ 32) ∧
      ∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) (target.isa.run (preLen acc) s) = v.toBitVec := by
  -- the value
  obtain ⟨s1, m1, T1, hm1, V1, K1⟩ : ∃ s1 m1, Track s a m1 s1 ∧ m1 = (valCode acc).length ∧
      (∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) s1 = v.toBitVec) ∧
      (∀ q, q ≠ X 15 → read_gpr 64 q s1 = read_gpr 64 q s) := by
    rcases hk : acc.kind with ⟨d, sg⟩ | src | v
    · exact ⟨s, 0, Track.start hpc, by simp [valCode, hk], by simp, fun _ _ => rfl⟩
    · exact ⟨s, 0, Track.start hpc, by simp [valCode, hk], by simp, fun _ _ => rfl⟩
    · have hv : valCode acc = movConst (X 15) v.toBitVec := by simp [valCode, hk]
      obtain ⟨T, G, O⟩ := const_block (by decide) v.toBitVec hpc herr (hv ▸ hasm.append_left)
      exact ⟨_, 4, T, by rw [hv]; rfl, fun v' h' => by
        cases h'; exact G, O⟩
  subst hm1
  have hasm2 : AsmAt s1 (a + BitVec.ofNat 64 (4 * (valCode acc).length)) (addrCode acc) :=
    AsmAt.of_frame T1.frame hasm.append_right
  have herr1 : read_err s1 = StateError.None := T1.err.trans herr
  -- the address
  obtain ⟨s2, m2, T2, hm2, A2, K2⟩ : ∃ s2 m2, Track s1 (a + BitVec.ofNat 64 (4 * (valCode acc).length))
      m2 s2 ∧ m2 = (addrCode acc).length ∧
      read_gpr 64 (X 13) s2 = BitVec.ofNat 64 (acc.addr φ % 2 ^ 32) ∧
      (∀ q, q ≠ X 13 → q ≠ X 14 → read_gpr 64 q s2 = read_gpr 64 q s1) := by
    rcases hb : acc.base with _ | b
    · have hc : addrCode acc = [movz (X 13) 0 (chunk acc.off.toBitVec 0),
          movk (X 13) 1 (chunk acc.off.toBitVec 1)] := by simp [addrCode, hb]
      obtain ⟨T, G, O⟩ := (Track.start T1.pc).lo32 hasm2 herr1 (r := X 13) (by decide)
        acc.off.toBitVec (by rw [hc]; simp) (by simp [hc]) (by simp [hc])
      refine ⟨_, 2, T, by rw [hc]; rfl, ?_, fun q h13 _ => O q h13⟩
      rw [G, addr_none_val]; simp [Acc.addr, hb]
    · have hc : addrCode acc = [movz (X 14) 0 (chunk acc.off.toBitVec 0),
          movk (X 14) 1 (chunk acc.off.toBitVec 1), addRegW (X 13) (regMap b) (X 14)] := by
        simp [addrCode, hb]
      obtain ⟨T, G, O⟩ := (Track.start T1.pc).lo32 hasm2 herr1 (r := X 14) (by decide)
        acc.off.toBitVec (by rw [hc]; simp) (by simp [hc]) (by simp [hc])
      have hw := regWrite_regStep (stepi (stepi s1)) (X 13)
        ((read_gpr 32 (regMap b) (stepi (stepi s1)) +
          read_gpr 32 (X 14) (stepi (stepi s1))).setWidth 64)
      rw [← exec_addRegW _ _ _ _ (by decide) (regMap_ne_31 b) (by decide)] at hw
      obtain ⟨T', G', O'⟩ := T.scratch hasm2 (by rw [hc]; simp) herr1 (r := X 13) (by decide)
        (by simpa [hc] using hw)
      refine ⟨_, 3, T', by rw [hc]; rfl, ?_, fun q h13 h14 => (O' q h13).trans (O q h14)⟩
      rw [G', read_gpr32, read_gpr32, G, O _ (regMap_ne_of_ge (by decide) |>.symm |> fun h e =>
        h e.symm), K1 _ (regMap_ne_of_ge (by decide) |>.symm |> fun h e => h e.symm)]
      have hbv : read_gpr 64 (regMap b) s = (φ.get b).toBitVec := hregs b
      rw [hbv]
      simp only [Acc.addr, hb]
      exact addr_some_val _ _
  subst hm2
  have T := T1.append T2
  have hlen : preLen acc = (valCode acc).length + (addrCode acc).length := rfl
  rw [hlen, T.run]
  refine ⟨T, A2, fun v hv => ?_⟩
  rw [K2 _ (by decide) (by decide)]; exact V1 v hv

/-! ## Block 2: one page, no wrap -/

/-- A word offset `δ < 2^18` encoded in imm19 is `4δ` bytes. -/
theorem imm19_off (δ : Nat) (h : δ < 2 ^ 18) :
    BitVec.signExtend 64 (BitVec.ofNat 19 δ ++ 0b00#2) = BitVec.ofNat 64 (4 * δ) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_append, Nat.shiftLeft_eq]; omega
  · rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_append, Nat.shiftLeft_eq]; omega

theorem nat_xor_eq_zero {x y : Nat} (h : x ^^^ y = 0) : x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

/-- `(a + k) ⊕ a < 4096` iff the octets `a` and `a + k` are on one page. -/
theorem xor_lt_page (a k : Nat) : ((a + k) ^^^ a) < 4096 ↔ a % 4096 + k < 4096 := by
  have h : ((a + k) ^^^ a) / 2 ^ 12 = (a + k) / 2 ^ 12 ^^^ a / 2 ^ 12 := Nat.xor_div_two_pow
  constructor
  · intro hx
    have : (a + k) / 2 ^ 12 ^^^ a / 2 ^ 12 = 0 := by rw [← h]; omega
    have := nat_xor_eq_zero this
    omega
  · intro hk
    have e : (a + k) / 2 ^ 12 = a / 2 ^ 12 := by omega
    have : ((a + k) ^^^ a) / 2 ^ 12 = 0 := by rw [h, e, Nat.xor_self]
    omega

theorem flagWrite_c {s s' : ArmState} {p : PState} (h : FlagWrite s s' p) : read_flag .C s' = p.c :=
  h.2.2.2.2.2.1

/-- The page check of an access of `n > 1` octets at `a < 2^32` (X13 = a). If the access stays on
    one page it falls through; otherwise it branches to `here + 4·3 + 4δ`. -/
theorem check_block (acc : Acc) (hn1 : acc.n ≠ 1) (hn : acc.n ≤ 8) (δ : Nat) (hδ : δ < 2 ^ 18)
    {s : ArmState} {here : BitVec 64} (hpc : read_pc s = here) (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (checkCode acc δ)) {a : Nat} (ha : a < 2 ^ 32)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) :
    Straight s here 4 (target.isa.run 4 s) ∧ KeepsNonScratch s (target.isa.run 4 s) ∧
      Frame s (target.isa.run 4 s) ∧
      read_gpr 64 (X 13) (target.isa.run 4 s) = BitVec.ofNat 64 a ∧
      read_pc (target.isa.run 4 s) =
        if a % 4096 + (acc.n - 1) < 4096 then here + BitVec.ofNat 64 (4 * 4)
        else here + BitVec.ofNat 64 (4 * 3) + BitVec.ofNat 64 (4 * δ) := by
  have hc : checkCode acc δ = [addImm (X 14) (X 13) (BitVec.ofNat 12 (acc.n - 1)),
      logReg 2#2 0#1 (X 14) (X 14) (X 13), cmpImm (X 14) 1#12 1#1,
      bCond 0b0010#4 (BitVec.ofNat 19 δ)] := by simp [checkCode, hn1]
  rw [hc] at hasm
  -- X14 := a + (n - 1)
  have hw1 := regWrite_regStep s (X 14) (read_gpr 64 (X 13) s + (BitVec.ofNat 12 (acc.n - 1)).setWidth 64)
  rw [← exec_addImm _ _ _ _ (by decide)] at hw1
  obtain ⟨T1, G1, O1⟩ := (Track.start hpc).scratch hasm (by simp) herr (r := X 14) (by decide)
    (by simpa using hw1)
  have v1 : read_gpr 64 (X 14) (stepi s) = BitVec.ofNat 64 (a + (acc.n - 1)) := by
    rw [G1, h13]; apply BitVec.eq_of_toNat_eq; simp; omega
  -- X14 := (a + n − 1) ⊕ a
  have hw2 := exec_logReg (stepi s) 2#2 0#1 (X 14) (X 14) (X 13) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by simp) herr (r := X 14) (by decide) (by simpa using hw2)
  have v2 : read_gpr 64 (X 14) (stepi (stepi s)) = BitVec.ofNat 64 ((a + (acc.n - 1)) ^^^ a) := by
    rw [G2, v1, O1 _ (by decide), h13]
    simp only [DPR.decode_op, DPR.exec_logical_shifted_reg_op]
    have hx : (a + (acc.n - 1)) ^^^ a < 2 ^ 64 :=
      lt_trans (Nat.xor_lt_two_pow (n := 33) (by omega) (by omega)) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a + (acc.n - 1) < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt hx]
  -- CMP X14, #4096
  obtain ⟨T3, G3, F3⟩ := T2.flag hasm (by simp) herr (by simpa using exec_cmpImm (stepi (stepi s)) (X 14) 1#12 1#1)
  have hC : read_flag .C (stepi (stepi (stepi s))) =
      if ((a + (acc.n - 1)) ^^^ a) < 4096 then 0#1 else 1#1 := by
    rw [flagWrite_c F3, v2]
    have : (18446744073709547519#64 : BitVec 64) = ~~~(4096#64) := by decide
    rw [this, cmp_c]
    have hx : ((a + (acc.n - 1)) ^^^ a) < 2 ^ 64 :=
      lt_trans (Nat.xor_lt_two_pow (n := 33) (by omega) (by omega)) (by decide)
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hx]
    simp
  -- B.HS
  have hx4 := exec_bCond (stepi (stepi (stepi s))) 0b0010#4 (BitVec.ofNat 19 δ)
  rw [cond_cs, hC, imm19_off δ hδ] at hx4
  have hrun : target.isa.run 4 s = stepi (stepi (stepi (stepi s))) := rfl
  rw [hrun]
  have key := xor_lt_page a (acc.n - 1)
  by_cases hp : a % 4096 + (acc.n - 1) < 4096
  · have hlt : ((a + (acc.n - 1)) ^^^ a) < 4096 := key.mpr hp
    simp only [hlt, if_true] at hx4
    obtain ⟨T4, G4⟩ := T3.fall hasm (by simp) herr (by simpa using hx4)
    refine ⟨T4.straight, T4.keep, T4.frame, by rw [G4, G3, O2 _ (by decide), O1 _ (by decide), h13], ?_⟩
    rw [if_pos hp, T4.pc]
  · have hge : ¬ ((a + (acc.n - 1)) ^^^ a) < 4096 := fun h => hp (key.mp h)
    simp only [hge, if_false] at hx4
    obtain ⟨S4, P4, G4, F4⟩ := T3.jump hasm (by simp) herr (by simpa using hx4)
    refine ⟨S4, fun q hq => (G4 q).trans (T3.keep q hq), S4.frame,
      by rw [G4, G3, O2 _ (by decide), O1 _ (by decide), h13], ?_⟩
    rw [if_neg hp, P4, T3.pc]

end Recomp.Arm64.Mem
