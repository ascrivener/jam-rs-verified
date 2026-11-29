import RecompArm64.Templates.Mem
import RecompArm64.Templates.Alu
import RecompArm64.Templates.MemBytes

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
      read_gpr 64 (X 15) (target.isa.run 4 s) = read_gpr 64 (X 15) s ∧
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
    refine ⟨T4.straight, T4.keep, T4.frame, by rw [G4, G3, O2 _ (by decide), O1 _ (by decide), h13],
      by rw [G4, G3, O2 _ (by decide), O1 _ (by decide)], ?_⟩
    rw [if_pos hp, T4.pc]
  · have hge : ¬ ((a + (acc.n - 1)) ^^^ a) < 4096 := fun h => hp (key.mp h)
    simp only [hge, if_false] at hx4
    obtain ⟨S4, P4, G4, F4⟩ := T3.jump hasm (by simp) herr (by simpa using hx4)
    refine ⟨S4, fun q hq => (G4 q).trans (T3.keep q hq), S4.frame,
      by rw [G4, G3, O2 _ (by decide), O1 _ (by decide), h13],
      by rw [G4, G3, O2 _ (by decide), O1 _ (by decide)], ?_⟩
    rw [if_neg hp, P4, T3.pc]

/-! ## Block 3: the permission byte -/

/-- The permission byte allows a read iff it is not 0, a write iff it is 2. -/
theorem accessible_permByte (μ : PVM.Memory) (w : Bool) (a : Nat) :
    Spec.Pvm.accessible μ w a =
      if w then decide (permByte (μ.pages.get? (a / 4096)) = 2#8)
      else !decide (permByte (μ.pages.get? (a / 4096)) = 0#8) := by
  cases w <;> simp only [Spec.Pvm.accessible, Spec.Pvm.readable_eq, Spec.Pvm.writable_eq,
      Std.ExtTreeMap.get?_eq_getElem?, Bool.false_eq_true, if_false, if_true]  <;>
    [exact (fun x => by rcases x with _ | (_ | _) <;> decide :
      ∀ x : Option PVM.Access, x.isSome = !decide (permByte x = 0#8)) _;
     exact (fun x => by rcases x with _ | (_ | _) <;> decide :
      ∀ x : Option PVM.Access, (x == some PVM.Access.write) = decide (permByte x = 2#8)) _]

theorem read_mem_bytes_one (a : BitVec 64) (s : ArmState) :
    (read_mem_bytes 1 a s).setWidth 64 = (read_mem a s).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [read_mem_bytes, BitVec.toNat_cast, BitVec.toNat_append]

theorem cbz_off (δ : Nat) (hδ : δ < 2 ^ 18) :
    (BitVec.ofNat 19 δ ++ 0b00#2).signExtend 64 = BitVec.ofNat 64 (4 * δ) := imm19_off δ hδ

/-- The permission check of an access at `a < 2^32` (X13 = a): X14 := perm[a >> 12]; on an
    inaccessible page it branches to `here + 4·(len − 1) + 4δ`, else falls through. -/
theorem perm_block (acc : Acc) (δ : Nat) (hδ : δ < 2 ^ 18) {L : Layout} {μ : PVM.Memory}
    {s : ArmState} {here : BitVec 64} (hpc : read_pc s = here) (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (permCode acc δ)) (hfix : Fixed target L s) (hmem : MemRel target L s μ)
    {a : Nat} (ha : a < 2 ^ 32) (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) :
    let m := (permCode acc δ).length
    Straight s here m (target.isa.run m s) ∧ KeepsNonScratch s (target.isa.run m s) ∧
      Frame s (target.isa.run m s) ∧
      read_gpr 64 (X 13) (target.isa.run m s) = BitVec.ofNat 64 a ∧
      read_gpr 64 (X 15) (target.isa.run m s) = read_gpr 64 (X 15) s ∧
      read_pc (target.isa.run m s) =
        if Spec.Pvm.accessible μ acc.w a then here + BitVec.ofNat 64 (4 * m)
        else here + BitVec.ofNat 64 (4 * (m - 1)) + BitVec.ofNat 64 (4 * δ) := by
  intro m
  -- X14 := a >>> 12
  have hw1 : RegWrite s (exec_inst (lsrImm (X 14) (X 13) 12#6) s) (X 14)
      (read_gpr 64 (X 13) s >>> (12#6 : BitVec 6).toNat) := by
    rw [exec_lsrImm _ _ _ _ (by decide) (by decide)]; exact regWrite_regStep _ _ _
  obtain ⟨T1, G1, O1⟩ := (Track.start hpc).scratch hasm (by simp [permCode]) herr (r := X 14)
    (by decide) (by simpa [permCode] using hw1)
  have hp : a / 4096 < numPages := by simp [numPages]; omega
  have v1 : read_gpr 64 (X 14) (stepi s) = BitVec.ofNat 64 (a / 4096) := by
    rw [G1, h13]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  -- X14 := perm byte
  have hw2 := regWrite_gpr_pc (stepi s) (X 14)
    ((read_mem_bytes 1 (read_gpr 64 permBaseReg (stepi s) + read_gpr 64 (X 14) (stepi s))
      (stepi s)).setWidth 64)
  rw [read_pc_write_gpr] at hw2
  have e2 := exec_ldrbReg (stepi s) (X 14) permBaseReg (X 14) (by decide) (by decide) (by decide)
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by simp [permCode]) herr (r := X 14) (by decide)
    (by simp only [permCode, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [e2]; exact hw2)
  have hT : read_gpr 64 permBaseReg (stepi s) = L.permBase := by
    rw [O1 _ (by decide)]; exact hfix.2.2.2.1
  have v2 : read_gpr 64 (X 14) (stepi (stepi s)) =
      (permByte (μ.pages.get? (a / 4096))).setWidth 64 := by
    rw [G2, hT, v1, read_mem_bytes_one]
    have := hmem.2 (a / 4096) hp
    simp only [target, isa] at this
    rw [T1.frame.2.1, this]
  have k13 : read_gpr 64 (X 13) (stepi (stepi s)) = BitVec.ofNat 64 a := by
    rw [O2 _ (by decide), O1 _ (by decide), h13]
  have k15 : read_gpr 64 (X 15) (stepi (stepi s)) = read_gpr 64 (X 15) s := by
    rw [O2 _ (by decide), O1 _ (by decide)]
  have hacc := accessible_permByte μ acc.w a
  rcases hw : acc.w
  · -- loads: CBZ W14
    have hc : permCode acc δ = [lsrImm (X 14) (X 13) 12#6, ldstReg 0#2 1#2 (X 14) permBaseReg (X 14),
        cbzW (X 14) (BitVec.ofNat 19 δ)] := by simp [permCode, hw]
    have hm : m = 3 := by simp [m, hc]
    rw [hw] at hacc
    simp only [Bool.false_eq_true, if_false] at hacc
    have hx3 := exec_cbzW (stepi (stepi s)) (X 14) (BitVec.ofNat 19 δ) (by decide)
    have hz : read_gpr 32 (X 14) (stepi (stepi s)) = 0#32 ↔
        permByte (μ.pages.get? (a / 4096)) = 0#8 := by
      rw [read_gpr32, v2]; constructor <;> intro h
      · apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
        have hl := (permByte (μ.pages.get? (a / 4096))).isLt
        simp at this ⊢; omega
      · rw [h]; rfl
    rw [cbz_off δ hδ] at hx3
    have hrun : target.isa.run m s = stepi (stepi (stepi s)) := by rw [hm]; rfl
    rw [hrun, hm, hacc]
    by_cases hb : permByte (μ.pages.get? (a / 4096)) = 0#8
    · rw [if_pos (hz.mpr hb)] at hx3
      obtain ⟨S3, P3, G3, F3⟩ := T2.jump hasm (by simp [hc]) herr (by simpa [hc] using hx3)
      refine ⟨S3, fun q hq => (G3 q).trans (T2.keep q hq), S3.frame, by rw [G3, k13],
        by rw [G3, k15], ?_⟩
      rw [P3, T2.pc, if_neg (by simpa using hb)]
    · rw [if_neg (fun h => hb (hz.mp h))] at hx3
      obtain ⟨T3, G3⟩ := T2.fall hasm (by simp [hc]) herr (by simpa [hc] using hx3)
      refine ⟨T3.straight, T3.keep, T3.frame, by rw [G3, k13], by rw [G3, k15], ?_⟩
      rw [T3.pc, if_pos (by simpa using hb)]
  · -- stores: CMP X14, #2; B.NE
    have hc : permCode acc δ = [lsrImm (X 14) (X 13) 12#6, ldstReg 0#2 1#2 (X 14) permBaseReg (X 14),
        cmpImm (X 14) 2#12 0#1, bCond 0b0001#4 (BitVec.ofNat 19 δ)] := by simp [permCode, hw]
    have hm : m = 4 := by simp [m, hc]
    rw [hw] at hacc
    simp only [if_true] at hacc
    obtain ⟨T3, G3, F3⟩ := T2.flag hasm (by simp [hc]) herr
      (by simpa [hc] using exec_cmpImm (stepi (stepi s)) (X 14) 2#12 0#1)
    have hZ : read_flag .Z (stepi (stepi (stepi s))) =
        if permByte (μ.pages.get? (a / 4096)) = 2#8 then 1#1 else 0#1 := by
      rw [F3.2.2.2.2.1, v2]
      have : (18446744073709551613#64 : BitVec 64) = ~~~(2#64) := by decide
      simp only [this, cmp_z]
      have hiff : (BitVec.setWidth 64 (permByte (μ.pages.get? (a / 4096))) = 2#64) ↔
          permByte (μ.pages.get? (a / 4096)) = 2#8 := by
        constructor <;> intro h
        · apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
          have hl := (permByte (μ.pages.get? (a / 4096))).isLt
          simp at this ⊢; omega
        · rw [h]; rfl
      by_cases hb : permByte (μ.pages.get? (a / 4096)) = 2#8
      · rw [if_pos (hiff.mpr hb), if_pos hb]
      · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
    have hx4 := exec_bCond (stepi (stepi (stepi s))) 0b0001#4 (BitVec.ofNat 19 δ)
    rw [cond_ne, hZ, imm19_off δ hδ] at hx4
    have hrun : target.isa.run m s = stepi (stepi (stepi (stepi s))) := by rw [hm]; rfl
    rw [hrun, hm, hacc]
    by_cases hb : permByte (μ.pages.get? (a / 4096)) = 2#8
    · simp only [hb, if_true] at hx4
      obtain ⟨T4, G4⟩ := T3.fall hasm (by simp [hc]) herr (by simpa [hc] using hx4)
      refine ⟨T4.straight, T4.keep, T4.frame, by rw [G4, G3, k13], by rw [G4, G3, k15], ?_⟩
      rw [T4.pc, if_pos (by simpa using hb)]
    · simp only [hb, if_false] at hx4
      obtain ⟨S4, P4, G4, F4⟩ := T3.jump hasm (by simp [hc]) herr (by simpa [hc] using hx4)
      refine ⟨S4, fun q hq => (G4 q).trans (T3.keep q hq), S4.frame, by rw [G4, G3, k13],
        by rw [G4, G3, k15], ?_⟩
      rw [P4, T3.pc, if_neg (by simpa using hb)]

/-! ## Block 4: the native access, then `B end` -/

theorem regsRel_write {s : ArmState} {φ : PVM.Regs} (h : RegsRel target s φ) (p : BitVec 64)
    (d : PVM.RegIdx) (u : UInt64) :
    RegsRel target (write_pc p (write_gpr 64 (regMap d) u.toBitVec s)) (φ.set d u) := by
  intro k
  show read_gpr 64 (regMap k) _ = _
  rw [read_gpr_write_pc, read_gpr_write_gpr, Spec.Pvm.regs_get_set]
  by_cases hk : k = d
  · subst hk; simp
  · rw [if_neg (fun e => hk (regMap_injective e)), if_neg hk]; exact h k

theorem imm26_off (k : Nat) (h : k < 2 ^ 24) :
    BitVec.signExtend 64 (BitVec.ofNat 26 k ++ 0b00#2) = BitVec.ofNat 64 (4 * k) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_append, Nat.shiftLeft_eq]; omega
  · rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_append, Nat.shiftLeft_eq]; omega

/-- The address register plus the region base. -/
theorem region_addr (L : Layout) (a : Nat) :
    L.memBase + BitVec.ofNat 64 a = L.memBase + BitVec.ofNat 64 a := rfl

theorem readN_mod (μ : PVM.Memory) (A n : Nat) : μ.readN (A % 2 ^ 32) n = μ.readN A n :=
  Spec.Pvm.readN_congr μ (by omega) n

theorem writeN_mod (μ : PVM.Memory) (A : Nat) (bs : List UInt8) :
    μ.writeN (A % 2 ^ 32) bs = μ.writeN A bs := Spec.Pvm.writeN_congr bs μ (by omega)

/-- What one step of the native access leaves. -/
structure AccessDone (L : Layout) (s s1 : ArmState) (here : BitVec 64) (φ' : PVM.Regs)
    (μ' : PVM.Memory) : Prop where
  pc : read_pc s1 = here + 4#64
  fetch : ∀ x, fetch_inst x s1 = fetch_inst x s
  err : read_err s1 = read_err s
  fixed : Fixed target L s1
  high : ∀ r : BitVec 5, 13 ≤ r.toNat → read_gpr 64 r s1 = read_gpr 64 r s
  regs : RegsRel target s1 φ'
  mem : MemRel target L s1 μ'
  conf : ∀ x, ¬ L.Writable x → read_mem x s1 = read_mem x s

theorem read_mem_write_gpr_pc (s : ArmState) (p : BitVec 64) (d : BitVec 5) (v : BitVec 64)
    (x : BitVec 64) : read_mem x (write_pc p (write_gpr 64 d v s)) = read_mem x s :=
  (frame_pc_gpr (s := s) p d v).2.1 x

theorem regsRel_frame {s s' : ArmState} {φ : PVM.Regs}
    (hk : ∀ k : PVM.RegIdx, read_gpr 64 (regMap k) s' = read_gpr 64 (regMap k) s)
    (h : RegsRel target s φ) : RegsRel target s' φ := fun k => (hk k).trans (h k)

/-- A store step leaves what `AccessDone` says, with jam-lean's `writeN`. -/
theorem store_done (L : Layout) (hd : LayoutDisjoint L) {n : Nat}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) {a : Nat} (ha : a < 2 ^ 32) (han : a + n ≤ 2 ^ 32)
    {s : ArmState} {here : BitVec 64} (hpc : read_pc s = here) (hfix : Fixed target L s)
    {φ : PVM.Regs} {μ : PVM.Memory} (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    {t : BitVec 5} (u : UInt64) (ht : read_gpr 64 t s = u.toBitVec) :
    AccessDone L s (write_pc (here + 4#64) (write_mem_bytes n (L.memBase + BitVec.ofNat 64 a)
      ((read_gpr 64 t s).setWidth (n * 8)) s)) here φ (μ.writeN a (PVM.Num.encodeLE n u.toNat)) := by
  have hg : ∀ q, read_gpr 64 q (write_pc (here + 4#64) (write_mem_bytes n (L.memBase +
      BitVec.ofNat 64 a) ((read_gpr 64 t s).setWidth (n * 8)) s)) = read_gpr 64 q s := fun q => by
    rw [read_gpr_write_pc]; simp only [read_gpr, r_of_write_mem_bytes]
  refine ⟨by rw [read_pc_write_pc], fun x => ?_, ?_, fixed_store L hd n a han _ s _ hfix,
    fun r _ => hg r, regsRel_frame (fun k => hg _) hregs, ?_, fun x hx => ?_⟩
  · simp only [write_pc, fetch_inst_of_w, fetch_inst_of_write_mem_bytes]
  · rw [read_err_write_pc]; simp only [read_err, r_of_write_mem_bytes]
  · have h := memRel_store L hd n s μ a ((read_gpr 64 t s).setWidth (n * 8)) hmem han
    have hv : ((read_gpr 64 t s).setWidth (n * 8)).toNat = u.toNat % 2 ^ (8 * n) := by
      rw [ht, BitVec.toNat_setWidth, Nat.mul_comm]; rfl
    rw [hv, Spec.Pvm.encodeLE_mod] at h
    exact memRel_frame (Frame.write_pc _ _) h
  · simp only [write_pc, read_mem_of_w]
    exact read_mem_store_outside L n a han _ s x (fun h => hx (.inl h))

/-- One step of the native access at B + a, `a = A mod 2^32` on one page. -/
theorem access_step {ins : PVM.Instr} {acc : Acc} (hacc : accOf ins = some acc) {L : Layout}
    (hd : LayoutDisjoint L) {s : ArmState} {here : BitVec 64} (hpc : read_pc s = here)
    (hfix : Fixed target L s) {φ : PVM.Regs} {μ : PVM.Memory} (hregs : RegsRel target s φ)
    (hmem : MemRel target L s μ) (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 (acc.addr φ % 2 ^ 32))
    (hpage : acc.addr φ % 2 ^ 32 % 4096 + acc.n ≤ 4096)
    (h15 : ∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) s = v.toBitVec) :
    AccessDone L s (exec_inst (accessInst acc) s) here (acc.post φ μ).1 (acc.post φ μ).2 := by
  have hn := accOf_n hacc
  generalize hA : acc.addr φ % 2 ^ 32 = a at h13 hpage
  have ha : a < 2 ^ 32 := hA ▸ Nat.mod_lt _ (by decide)
  have han : a + acc.n ≤ 2 ^ 32 := by omega
  have hB : read_gpr 64 memBaseReg s + read_gpr 64 (X 13) s = L.memBase + BitVec.ofNat 64 a := by
    rw [h13]; congr 1; exact hfix.2.2.1
  have hreadN : μ.readN (acc.addr φ) acc.n = μ.readN a acc.n := by rw [← hA, readN_mod]
  have hwriteN : ∀ bs, μ.writeN (acc.addr φ) bs = μ.writeN a bs := fun bs => by rw [← hA, writeN_mod]
  have hload := memRel_load L s μ hmem acc.n a han
  unfold Acc.post accessInst
  rcases hk : acc.kind with ⟨d, sg⟩ | src | v
  · cases sg
    · -- unsigned load
      simp only [Bool.false_eq_true, if_false]
      rw [exec_load acc.n hn s _ _ _ (regMap_ne_31 d) (by decide) (by decide), hB, hpc, hreadN]
      have hv : (read_mem_bytes acc.n (L.memBase + BitVec.ofNat 64 a) s).setWidth 64 =
          (UInt64.ofNat (id (PVM.Num.decodeLE (μ.readN a acc.n)))).toBitVec := by
        rw [Spec.Pvm.toBitVec_ofNat]; simp only [id]; rw [← hload]
        apply BitVec.eq_of_toNat_eq; simp
      rw [hv]
      refine ⟨by rw [read_pc_write_pc], fun x => ?_, ?_, ?_, fun r hr => ?_, regsRel_write hregs _ d _,
        memRel_frame (frame_pc_gpr _ _ _) hmem, fun x _ => read_mem_write_gpr_pc _ _ _ _ x⟩
      · exact (frame_pc_gpr _ _ _).1 x
      · exact (frame_pc_gpr _ _ _).2.2
      · exact fixed_frame (frame_pc_gpr _ _ _) (fun r h1 _ => by
          rw [read_gpr_write_pc, read_gpr_write_gpr, if_neg (fun e => regMap_ne_of_ge (k := d) (by omega) e.symm)]) hfix
      · rw [read_gpr_write_pc, read_gpr_write_gpr, if_neg (fun e => regMap_ne_of_ge (k := d) (by omega) e.symm)]
    · -- signed load
      have hs := accOf_signed hacc hk
      simp only [if_true]
      rw [exec_loadS acc.n hs s _ _ _ (regMap_ne_31 d) (by decide) (by decide), hB, hpc, hreadN]
      have hv : (read_mem_bytes acc.n (L.memBase + BitVec.ofNat 64 a) s).signExtend 64 =
          (UInt64.ofNat (PVM.Num.sext acc.n (PVM.Num.decodeLE (μ.readN a acc.n)))).toBitVec := by
        rw [sext_bv acc.n hs, ← hload]
        generalize read_mem_bytes acc.n (L.memBase + BitVec.ofNat 64 a) s = x
        rcases hs with h | h | h <;> revert x <;> rw [h] <;> intro x <;> simp
      rw [hv]
      refine ⟨by rw [read_pc_write_pc], fun x => ?_, ?_, ?_, fun r hr => ?_, regsRel_write hregs _ d _,
        memRel_frame (frame_pc_gpr _ _ _) hmem, fun x _ => read_mem_write_gpr_pc _ _ _ _ x⟩
      · exact (frame_pc_gpr _ _ _).1 x
      · exact (frame_pc_gpr _ _ _).2.2
      · exact fixed_frame (frame_pc_gpr _ _ _) (fun r h1 _ => by
          rw [read_gpr_write_pc, read_gpr_write_gpr, if_neg (fun e => regMap_ne_of_ge (k := d) (by omega) e.symm)]) hfix
      · rw [read_gpr_write_pc, read_gpr_write_gpr, if_neg (fun e => regMap_ne_of_ge (k := d) (by omega) e.symm)]
  · -- register store
    dsimp only
    rw [exec_store acc.n hn s _ _ _ (regMap_ne_31 src) (by decide) (by decide), hB, hpc, hwriteN]
    exact store_done L hd hn ha han hpc hfix hregs hmem _ (hregs src)
  · -- immediate store
    dsimp only
    rw [exec_store acc.n hn s _ _ _ (by decide) (by decide) (by decide), hB, hpc, hwriteN]
    exact store_done L hd hn ha han hpc hfix hregs hmem _ (h15 v hk)

/-! ## Block 5: the call to the slow path -/

/-- The call sequence from `here` to `t`: straight up to its last step, then at `t` with
    X30 = here + 4·len; only X16 and X30 change. -/
theorem call_block (near : Bool) {s : ArmState} {here t : BitVec 64} (hpc : read_pc s = here)
    (herr : read_err s = StateError.None) (hasm : AsmAt s here (callCode near here t))
    (hfit : near = true → bFits (t - here) = true) :
    let m := (callCode near here t).length
    Straight s here m (target.isa.run m s) ∧ read_pc (target.isa.run m s) = t ∧
      read_gpr 64 linkReg (target.isa.run m s) = here + BitVec.ofNat 64 (4 * m) ∧
      ∀ r, r ≠ X 16 → r ≠ X 17 → r ≠ linkReg →
        read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s := by
  intro m
  cases near
  · -- ADR X30, #32; then the far jump
    have hm : m = 8 := rfl
    rw [show callCode false here t = adr linkReg (BitVec.ofNat 21 32) :: farJump (here + 4#64) t
      from rfl] at hasm
    set d := t - (here + 4#64) with hd
    -- 1: X30 := here + 32
    have hs1 : stepi s = write_pc (read_pc s + 4#64)
        (write_gpr 64 linkReg (read_pc s + (BitVec.ofNat 21 32).signExtend 64) s) := by
      rw [step_asm hasm hpc herr]; exact exec_adr s _ _ (by decide)
    have e32 : (BitVec.ofNat 21 32).signExtend 64 = BitVec.ofNat 64 32 := by decide
    rw [e32, hpc] at hs1
    have F1 : Frame s (stepi s) := hs1 ▸ frame_pc_gpr _ _ _
    have S1 : Straight s here 1 (stepi s) := (Straight.zero hpc).snoc (by simp [hpc]) F1
    have p1 : read_pc (stepi s) = here + 4#64 := by rw [hs1, read_pc_write_pc]
    have g1 : ∀ r, read_gpr 64 r (stepi s) = if r = linkReg then here + BitVec.ofNat 64 32
        else read_gpr 64 r s := fun r => by rw [hs1, read_gpr_write_pc, read_gpr_write_gpr]
    have hasmF : AsmAt s (here + 4#64) (farJump (here + 4#64) t) := hasm.tail
    -- 2–8: the far jump, from stepi s
    have herr1 : read_err (stepi s) = StateError.None := F1.2.2.trans herr
    have hasm2 : AsmAt (stepi s) (here + 4#64) (farJump (here + 4#64) t) := AsmAt.of_frame F1 hasmF
    have hlF : (farJump (here + 4#64) t).length = 7 := rfl
    -- ADR X16, #0
    have hw2 : RegWrite (stepi s) (exec_inst (adr (X 16) 0#21) (stepi s)) (X 16) (here + 4#64) := by
      rw [exec_adr _ _ _ (by decide), p1]
      have := regWrite_gpr_pc (stepi s) (X 16) (here + 4#64 + (0#21 : BitVec 21).signExtend 64)
      rw [read_pc_write_gpr, p1] at this
      simpa using this
    have T0 : Straight (stepi s) (here + 4#64) 0 (stepi s) := Straight.zero p1
    have step2 := T0.next hasm2 (by rw [hlF]; omega) herr1 (by simp [p1])
    rw [show (farJump (here + 4#64) t)[0] = adr (X 16) 0#21 from rfl] at step2
    rw [← step2] at hw2
    have T1 := T0.snoc (by simp [p1]) hw2.1
    -- MOVZ / MOVK X17
    have mov : ∀ (k : Nat) (x : ArmInst) (s' : ArmState) (v : BitVec 64),
        Straight (stepi s) (here + 4#64) k s' → k < 7 → (farJump (here + 4#64) t)[k]? = some x →
        read_pc s' = here + 4#64 + BitVec.ofNat 64 (4 * k) →
        RegWrite s' (exec_inst x s') (X 17) v →
        Straight (stepi s) (here + 4#64) (k + 1) (stepi s') ∧
          read_pc (stepi s') = here + 4#64 + BitVec.ofNat 64 (4 * (k + 1)) ∧
          ∀ r, read_gpr 64 r (stepi s') = if r = X 17 then v else read_gpr 64 r s' := by
      intro k x s' v Sk hk hx hp hw
      have hxk : (farJump (here + 4#64) t)[k]'(by rw [hlF]; omega) = x := by
        rw [List.getElem?_eq_some_iff] at hx; obtain ⟨_, hx⟩ := hx; exact hx
      have hs' := Sk.next hasm2 (by rw [hlF]; omega) herr1 hp
      rw [hxk] at hs'
      rw [← hs'] at hw
      exact ⟨Sk.snoc hp hw.1, by rw [hw.2.1, hp, pc4], hw.2.2⟩
    have hr17 : X 17 ≠ 31#5 := by decide
    obtain ⟨T2, P2, G2⟩ := mov 1 _ _ _ T1 (by omega) rfl (by rw [hw2.2.1, p1]; try simp)
      (regWrite_movz _ hr17 0 (chunk d 0))
    obtain ⟨T3, P3, G3⟩ := mov 2 _ _ _ T2 (by omega) rfl P2 (regWrite_movk _ hr17 1 (chunk d 1))
    obtain ⟨T4, P4, G4⟩ := mov 3 _ _ _ T3 (by omega) rfl P3 (regWrite_movk _ hr17 2 (chunk d 2))
    obtain ⟨T5, P5, G5⟩ := mov 4 _ _ _ T4 (by omega) rfl P4 (regWrite_movk _ hr17 3 (chunk d 3))
    set s5 := stepi (stepi (stepi (stepi (stepi (stepi s)))))
    have v17 : read_gpr 64 (X 17) s5 = d := by
      rw [G5, if_pos rfl, G4, if_pos rfl, G3, if_pos rfl, G2, if_pos rfl]
      simp only [chunk, BitVec.toNat_ofNat]
      have := partInstall4 d
      simpa using this
    -- ADD X16, X16, X17
    have hs6 := T5.next hasm2 (by rw [hlF]; omega) herr1 P5
    rw [show (farJump (here + 4#64) t)[5] = addReg (X 16) (X 16) (X 17) from rfl,
      exec_addReg _ _ _ _ (by decide) (by decide) (by decide)] at hs6
    have v16 : read_gpr 64 (X 16) s5 = here + 4#64 := by
      rw [G5, if_neg (by decide), G4, if_neg (by decide), G3, if_neg (by decide), G2,
        if_neg (by decide), hw2.2.2, if_pos rfl]
    rw [v16, v17, hd, BitVec.add_comm, BitVec.sub_add_cancel] at hs6
    have T6 := T5.snoc P5 (hs6 ▸ regStep_frame _ _ _)
    have P6 : read_pc (stepi s5) = here + 4#64 + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6, regStep_pc, P5, pc4]
    -- BR X16
    have hs7 := T6.next hasm2 (by rw [hlF]; omega) herr1 P6
    rw [show (farJump (here + 4#64) t)[6] = brReg (X 16) from rfl, exec_brReg] at hs7
    have T7 := T6.snoc P6 (hs7 ▸ Frame.write_pc _ _)
    have hrun : target.isa.run m s = stepi (stepi s5) := by rw [hm]; rfl
    rw [hrun]
    have gF : ∀ r, r ≠ X 16 → r ≠ X 17 → read_gpr 64 r (stepi (stepi s5)) = read_gpr 64 r (stepi s) :=
      fun r h16 h17 => by
        rw [hs7, read_gpr_write_pc, hs6, regStep_gpr, if_neg h16, G5, if_neg h17, G4, if_neg h17,
          G3, if_neg h17, G2, if_neg h17, hw2.2.2, if_neg h16]
    refine ⟨?_, ?_, ?_, fun r h16 h17 h30 => ?_⟩
    · have := S1.append (show Straight (stepi s) (here + BitVec.ofNat 64 (4 * 1)) 7 _ by simpa using T7)
      rw [hm]; exact this
    · rw [hs7, read_pc_write_pc, hs6, regStep_gpr, if_pos rfl]
    · rw [gF _ (by decide) (by decide), g1, if_pos rfl, hm]
    · rw [gF r h16 h17, g1, if_neg h30]
  · -- BL
    have hm : m = 1 := rfl
    have hc : callCode true here t = [blImm (bField (t - here))] := rfl
    rw [hc] at hasm
    have hfit' : BitVec.signExtend 64 (bField (t - here) ++ 0b00#2) = t - here := by
      simpa [bFits] using hfit rfl
    have hs : stepi s = write_pc (read_pc s + (bField (t - here) ++ 0b00#2).signExtend 64)
        (write_gpr 64 30#5 (read_pc s + 4#64) s) := by
      rw [step_asm hasm hpc herr]; exact exec_blImm s _
    rw [hfit', hpc] at hs
    have hrun : target.isa.run m s = stepi s := by rw [hm]; rfl
    rw [hrun]
    refine ⟨?_, ?_, ?_, fun r h16 _ h30 => ?_⟩
    · have := (Straight.zero hpc).snoc (by simp [hpc]) (hs ▸ frame_pc_gpr _ _ _)
      rw [hm]; exact this
    · rw [hs, read_pc_write_pc, BitVec.add_comm]; exact BitVec.sub_add_cancel t here
    · rw [hs, read_gpr_write_pc, read_gpr_write_gpr]; simp [linkReg, hm]
    · rw [hs, read_gpr_write_pc, read_gpr_write_gpr, if_neg (by simpa [linkReg] using h30)]

/-! ## Block 6: after a successful slow load, the value into φ_d -/

theorem sext_shifts (v : BitVec 64) (w : Nat) (hw0 : 0 < w) (hw : w < 64) :
    (v <<< (64 - w)).sshiftRight (64 - w) = BitVec.signExtend 64 (v.setWidth w) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  by_cases h : i < w
  · simp [hi, h, BitVec.getLsbD_shiftLeft, show 64 - w + i < 64 by omega, show ¬ 64 ≤ i by omega,
      show 64 - w + i - (64 - w) = i by omega]
  · simp [hi, h, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last, show ¬ 64 ≤ i by omega,
      show ¬ 64 - w + i < 64 by omega, BitVec.getMsbD, show 64 - 1 - (64 - w) = w - 1 by omega,
      show w - 1 < 64 by omega, show 64 - w ≤ 63 by omega, show w - 1 < w by omega]

theorem regsRel_regStep {s : ArmState} {φ : PVM.Regs} (h : RegsRel target s φ)
    (d : PVM.RegIdx) (u : UInt64) :
    RegsRel target (regStep s (regMap d) u.toBitVec) (φ.set d u) := by
  intro k
  show read_gpr 64 (regMap k) _ = _
  rw [regStep_gpr, Spec.Pvm.regs_get_set]
  by_cases hk : k = d
  · subst hk; simp
  · rw [if_neg (fun e => hk (regMap_injective e)), if_neg hk]; exact h k

theorem regStep_high (s : ArmState) (d : PVM.RegIdx) (v : BitVec 64) (r : BitVec 5)
    (hr : 13 ≤ r.toNat) : read_gpr 64 r (regStep s (regMap d) v) = read_gpr 64 r s := by
  rw [regStep_gpr, if_neg (fun e => regMap_ne_of_ge (k := d) hr e.symm)]

/-- After a successful slow load (X15 = the loaded value), φ_d gets it, sign-extended for
    signed loads. Nothing for stores. -/
theorem fix_block {ins : PVM.Instr} {acc : Acc} (hacc : accOf ins = some acc) {s : ArmState}
    {here : BitVec 64} (hpc : read_pc s = here) (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (fixCode acc)) {φ : PVM.Regs} {μ : PVM.Memory} (hregs : RegsRel target s φ)
    (h15 : ∀ d sg, acc.kind = .load d sg →
      read_gpr 64 (X 15) s = BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN (acc.addr φ) acc.n))) :
    let m := (fixCode acc).length
    Straight s here m (target.isa.run m s) ∧
      read_pc (target.isa.run m s) = here + BitVec.ofNat 64 (4 * m) ∧
      (∀ r : BitVec 5, 13 ≤ r.toNat → read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s) ∧
      RegsRel target (target.isa.run m s) (acc.post φ μ).1 := by
  intro m
  unfold Acc.post
  rcases hk : acc.kind with ⟨d, sg⟩ | src | v
  · have hv := h15 d sg hk
    have hlt := Spec.Pvm.decodeLE_readN_lt μ (acc.addr φ) acc.n
    cases sg
    · -- MOV Xd, X15
      have hc : fixCode acc = [lsrImm (regMap d) (X 15) 0#6] := by simp [fixCode, hk]
      have hm : m = 1 := by simp [m, hc]
      rw [hc] at hasm
      have hs : stepi s = regStep s (regMap d) (read_gpr 64 (X 15) s >>> (0#6 : BitVec 6).toNat) := by
        rw [step_asm hasm hpc herr]; exact exec_lsrImm s _ _ _ (regMap_ne_31 d) (by decide)
      have hval : read_gpr 64 (X 15) s >>> (0#6 : BitVec 6).toNat =
          (UInt64.ofNat (id (PVM.Num.decodeLE (μ.readN (acc.addr φ) acc.n)))).toBitVec := by
        rw [hv, Spec.Pvm.toBitVec_ofNat]; simp
      rw [hval] at hs
      have hrun : target.isa.run m s = stepi s := by rw [hm]; rfl
      rw [hrun, hs]
      refine ⟨?_, ?_, fun r hr => regStep_high _ _ _ _ hr, ?_⟩
      · have := (Straight.zero hpc).snoc (by simp [hpc]) (hs ▸ regStep_frame _ _ _)
        rw [hm]; rw [hs] at this; exact this
      · rw [regStep_pc, hpc, hm]
      · simpa using regsRel_regStep hregs d _
    · -- LSL then ASR by 64 − 8n
      have hs3 := accOf_signed hacc hk
      have hc : fixCode acc = [lslImm (regMap d) (X 15) (BitVec.ofNat 6 (64 - 8 * acc.n)),
          asrImm (regMap d) (regMap d) (BitVec.ofNat 6 (64 - 8 * acc.n))] := by simp [fixCode, hk]
      have hm : m = 2 := by simp [m, hc]
      rw [hc] at hasm
      have hk6 : (BitVec.ofNat 6 (64 - 8 * acc.n)).toNat = 64 - 8 * acc.n := by
        rcases hs3 with h | h | h <;> rw [h] <;> decide
      have hs1 : stepi s = regStep s (regMap d) (read_gpr 64 (X 15) s <<< (64 - 8 * acc.n)) := by
        rw [step_asm hasm hpc herr]
        have := exec_lslImm s (regMap d) (X 15) (BitVec.ofNat 6 (64 - 8 * acc.n)) (regMap_ne_31 d)
          (by decide)
        rw [hk6] at this; exact this
      have hF1 : Frame s (stepi s) := hs1 ▸ regStep_frame _ _ _
      have hpc1 : read_pc (stepi s) = here + 4#64 := by rw [hs1, regStep_pc, hpc]
      have hs2 : stepi (stepi s) = regStep (stepi s) (regMap d)
          ((read_gpr 64 (regMap d) (stepi s)).sshiftRight (64 - 8 * acc.n)) := by
        rw [step_asm (AsmAt.of_frame hF1 hasm.tail) hpc1 (hF1.2.2.trans herr)]
        have := exec_asrImm (stepi s) (regMap d) (regMap d) (BitVec.ofNat 6 (64 - 8 * acc.n))
          (regMap_ne_31 d) (regMap_ne_31 d)
        rw [hk6] at this; exact this
      have hval : (read_gpr 64 (regMap d) (stepi s)).sshiftRight (64 - 8 * acc.n) =
          (UInt64.ofNat ((if true = true then PVM.Num.sext acc.n else id)
            (PVM.Num.decodeLE (μ.readN (acc.addr φ) acc.n)))).toBitVec := by
        rw [hs1, regStep_gpr, if_pos rfl, sext_shifts _ _ (by omega) (by omega), hv, if_pos rfl,
          sext_bv acc.n hs3]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mul_comm] at hlt
        rcases hs3 with h | h | h <;> rw [h] at hlt ⊢ <;> norm_num at hlt ⊢ <;> omega
      rw [hval] at hs2
      have hrun : target.isa.run m s = stepi (stepi s) := by rw [hm]; rfl
      rw [hrun, hs2]
      refine ⟨?_, ?_, fun r hr => ?_, ?_⟩
      · have S1 := (Straight.zero hpc).snoc (by simp [hpc]) hF1
        have S2 := S1.snoc (by rw [hpc1]; try simp) (hs2 ▸ regStep_frame _ _ _)
        rw [hm]; rw [hs2] at S2; exact S2
      · rw [regStep_pc, hpc1, hm, BitVec.add_assoc]; congr 1
      · rw [regStep_high _ _ _ _ hr, hs1, regStep_high _ _ _ _ hr]
      · intro k
        show read_gpr 64 (regMap k) _ = _
        rw [regStep_gpr, hs1, regStep_gpr, Spec.Pvm.regs_get_set]
        by_cases hkd : k = d
        · subst hkd; simp
        · rw [if_neg (fun e => hkd (regMap_injective e)), if_neg (fun e => hkd (regMap_injective e)),
            if_neg hkd]; exact hregs k
  · have hc : fixCode acc = [] := by simp [fixCode, hk]
    have hm : m = 0 := by simp [m, hc]
    rw [hm, show target.isa.run 0 s = s from rfl]
    exact ⟨Straight.zero hpc, by simp [hpc], fun _ _ => rfl, by simpa using hregs⟩
  · have hc : fixCode acc = [] := by simp [fixCode, hk]
    have hm : m = 0 := by simp [m, hc]
    rw [hm, show target.isa.run 0 s = s from rfl]
    exact ⟨Straight.zero hpc, by simp [hpc], fun _ _ => rfl, by simpa using hregs⟩

end Recomp.Arm64.Mem
