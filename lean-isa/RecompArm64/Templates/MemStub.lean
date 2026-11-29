import RecompArm64.Templates.MemTemplate

/-!
# The shared memory slow path (group 2b): its code

Placed at `S = stubBase + stubs.mem_slow`. Word layout (offsets from `S`):

| words | what |
|---|---|
| 0–15 | entry `j = slowIndex n w`: `MOVZ X16, #n ; B common_w` |
| 16–30 | `common_r` (loads): two page checks, then the octet loop into X15, `RET` |
| 31–46 | `common_w` (stores): two page checks, then the octet loop from X15, `RET` |
| 47–49 | `bad2`: X17 := (a + n − 1) mod 2^32, `B exc` |
| 50 | `bad1`: X17 := a (falls into `exc`) |
| 51–58 | `exc`: X17 := page base; below 2^16 `B.LO` the panic stub; else X13 := 4 (F), X15 := ı, X14 := page base, `B` the exit stub |

Inputs (`SlowPathOK`): X13 = a, X14 = ı, X15 = the value (stores), X16 is overwritten with n,
X30 = the return address. Scratch: X13–X17. Addresses are 32-bit sums (`ADD W`), so the 2^32 wrap
is free. Branches to the panic and exit stubs use offset fields given by the layout
(`panicF` for the `B.LO` at word 54, `exitF` for the `B` at word 58).
-/

namespace Recomp.Arm64.Mem

open RecompilerCore Spec.Recomp

/-- Word-offset field for a branch from word `from` to word `to` of the stub. -/
def off19 (fr dst : Nat) : BitVec 19 := BitVec.ofInt 19 ((dst : Int) - fr)
def off26 (fr dst : Nat) : BitVec 26 := BitVec.ofInt 26 ((dst : Int) - fr)

/-- Entry `j` (words `2j`, `2j + 1`). -/
def stubEntry (j : Nat) : List ArmInst :=
  let n := match j % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 8
  let target := if j < 4 then 16 else 31
  [movz (X 16) 0 (BitVec.ofNat 16 n), bImm (off26 (2 * j + 1) target)]

/-- `common_r` (words 16–30). -/
def commonR : List ArmInst :=
  [lsrImm (X 17) (X 13) 12#6, ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cbzW (X 17) (off19 18 50),
   addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12, lsrImm (X 17) (X 17) 12#6,
   ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cbzW (X 17) (off19 23 47),
   movz (X 15) 0 0#16,
   -- loop (words 25–29)
   subImmW (X 16) (X 16) 1#12, addRegW (X 17) (X 13) (X 16),
   ldstReg 0#2 1#2 (X 17) memBaseReg (X 17), orrLsl (X 15) (X 17) (X 15) 8#6,
   cbnzW (X 16) (off19 29 25),
   retReg linkReg]

/-- `common_w` (words 31–46). -/
def commonW : List ArmInst :=
  [lsrImm (X 17) (X 13) 12#6, ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cmpImm (X 17) 2#12 0#1,
   bCond 0b0001#4 (off19 34 50),
   addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12, lsrImm (X 17) (X 17) 12#6,
   ldstReg 0#2 1#2 (X 17) permBaseReg (X 17), cmpImm (X 17) 2#12 0#1,
   bCond 0b0001#4 (off19 40 47),
   -- loop (words 41–45)
   ldstReg 0#2 0#2 (X 15) memBaseReg (X 13), addImmW (X 13) (X 13) 1#12,
   lsrImm (X 15) (X 15) 8#6, subImmW (X 16) (X 16) 1#12, cbnzW (X 16) (off19 45 41),
   retReg linkReg]

/-- `bad2`, `bad1`, `exc` (words 47–58). -/
def excCode (panicF : BitVec 19) (exitF : BitVec 26) : List ArmInst :=
  [addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12, bImm (off26 49 51),
   lsrImm (X 17) (X 13) 0#6,
   lsrImm (X 17) (X 17) 12#6, lslImm (X 17) (X 17) 12#6, cmpImm (X 17) 16#12 1#1,
   bCond 0b0011#4 panicF,
   movz (X 13) 0 4#16, lsrImm (X 15) (X 14) 0#6, lsrImm (X 14) (X 17) 0#6, bImm exitF]

/-- **The slow-path stub.** -/
def slowStub (panicF : BitVec 19) (exitF : BitVec 26) : List ArmInst :=
  ((List.range 8).flatMap stubEntry) ++ commonR ++ commonW ++ excCode panicF exitF

theorem slowStub_length (panicF : BitVec 19) (exitF : BitVec 26) :
    (slowStub panicF exitF).length = 59 := by
  simp [slowStub, stubEntry, commonR, commonW, excCode, List.range_succ]

/-- The entry of (n, w): word `2 · slowIndex n w`. -/
def slowEntryAt (S : BitVec 64) (n : Nat) (w : Bool) : BitVec 64 :=
  S + BitVec.ofNat 64 (8 * slowIndex n w)

/-! ## The stubs the slow path exits through

Local copies of 2c's contracts (`claude/recomp-control`, `Templates/Control.lean`), identical
definitions; replaced by an import once they are in a shared file. -/

def exitCharged : PVM.Status → Bool
  | .fault _ => true
  | .host _ => true
  | _ => false

def PanicOK (L : Layout) (p : BitVec 64) : Prop :=
  ∀ (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory),
    read_pc s = p → Fixed target L s → RegsRel target s φ → MemRel target L s μ →
    read_gpr 64 gasReg s = gas.toBitVec →
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s) ⟨.panic, 0, gas, false, φ, μ⟩

def ExitOK (L : Layout) (e : BitVec 64) : Prop :=
  ∀ (s : ArmState) (r : PVM.Result),
    read_pc s = e → Fixed target L s → RegsRel target s r.regs → MemRel target L s r.mem →
    read_gpr 64 gasReg s = r.gas.toBitVec →
    read_gpr 64 (X 13) s = (statusWords r.status).1 →
    read_gpr 64 (X 14) s = (statusWords r.status).2 →
    read_gpr 64 (X 15) s = BitVec.ofNat 64 r.pc →
    r.charged = exitCharged r.status →
    ∃ m, 0 < m ∧ Segment target L s m ∧ AtExit target L (target.isa.run m s) r

/-! ## Tracking a straight run of the stub (scratch X13–X17) -/

def KeepS (s s' : ArmState) : Prop :=
  ∀ q : BitVec 5, (q.toNat < 13 ∨ 18 ≤ q.toNat) → read_gpr 64 q s' = read_gpr 64 q s

structure STrack (s₀ : ArmState) (a : BitVec 64) (m : Nat) (s : ArmState) : Prop where
  straight : Straight s₀ a m s
  pc : read_pc s = a + BitVec.ofNat 64 (4 * m)
  keep : KeepS s₀ s

theorem STrack.start {s : ArmState} {a : BitVec 64} (hpc : read_pc s = a) : STrack s a 0 s :=
  ⟨Straight.zero hpc, by simp [hpc], fun _ _ => rfl⟩

theorem STrack.run {s₀ s : ArmState} {a : BitVec 64} {m : Nat} (h : STrack s₀ a m s) :
    target.isa.run m s₀ = s := h.straight.1

theorem STrack.frame {s₀ s : ArmState} {a : BitVec 64} {m : Nat} (h : STrack s₀ a m s) :
    Frame s₀ s := h.straight.frame

theorem STrack.scratch {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : STrack s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None) {r : BitVec 5} (hr : 13 ≤ r.toNat ∧ r.toNat < 18)
    {v : BitVec 64} (hx : RegWrite s (exec_inst xs[m] s) r v) :
    STrack s₀ a (m + 1) (stepi s) ∧ read_gpr 64 r (stepi s) = v ∧
      ∀ q, q ≠ r → read_gpr 64 q (stepi s) = read_gpr 64 q s := by
  have hs := h.straight.next hasm hm herr h.pc
  rw [← hs] at hx
  refine ⟨⟨h.straight.snoc h.pc hx.1, by rw [hx.2.1, h.pc, pc4], fun q hq => ?_⟩, ?_, fun q hq => ?_⟩
  · rw [hx.2.2, if_neg (fun e => by subst e; omega), h.keep q hq]
  · rw [hx.2.2, if_pos rfl]
  · rw [hx.2.2, if_neg hq]

theorem STrack.flag {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : STrack s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None) {p : PState}
    (hx : FlagWrite s (exec_inst xs[m] s) p) :
    STrack s₀ a (m + 1) (stepi s) ∧ (∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s) ∧
      FlagWrite s (stepi s) p := by
  have hs := h.straight.next hasm hm herr h.pc
  rw [← hs] at hx
  exact ⟨⟨h.straight.snoc h.pc hx.1, by rw [hx.2.1, h.pc, pc4], fun q hq =>
    (hx.2.2.1 q).trans (h.keep q hq)⟩, hx.2.2.1, hx⟩

theorem STrack.jump {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : STrack s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None) {t : BitVec 64}
    (hx : exec_inst xs[m] s = write_pc t s) :
    Straight s₀ a (m + 1) (stepi s) ∧ read_pc (stepi s) = t ∧
      (∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s) ∧ KeepS s₀ (stepi s) := by
  have hs := (h.straight.next hasm hm herr h.pc).trans hx
  have hF : Frame s (stepi s) := hs ▸ Frame.write_pc _ _
  have hg : ∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s := fun q => by rw [hs, read_gpr_write_pc]
  exact ⟨h.straight.snoc h.pc hF, by rw [hs, read_pc_write_pc], hg,
    fun q hq => (hg q).trans (h.keep q hq)⟩

theorem STrack.fall {s₀ s : ArmState} {a : BitVec 64} {m : Nat} {xs : List ArmInst}
    (h : STrack s₀ a m s) (hasm : AsmAt s₀ a xs) (hm : m < xs.length)
    (herr : read_err s₀ = StateError.None)
    (hx : exec_inst xs[m] s = write_pc (read_pc s + 4#64) s) :
    STrack s₀ a (m + 1) (stepi s) ∧ (∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s) := by
  obtain ⟨S, P, G, K⟩ := h.jump hasm hm herr hx
  exact ⟨⟨S, by rw [P, h.pc, pc4], K⟩, G⟩

theorem keepS_inv {L : Layout} {s s' : ArmState} {φ : PVM.Regs} {μ : PVM.Memory} {gas : UInt64}
    (hF : Frame s s') (hK : KeepS s s') (hfix : Fixed target L s)
    (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec) :
    Fixed target L s' ∧ RegsRel target s' φ ∧ MemRel target L s' μ ∧
      read_gpr 64 gasReg s' = gas.toBitVec :=
  ⟨fixed_frame hF (fun r h1 _ => hK r (.inr (by omega))) hfix,
    fun k => (hK _ (.inl (regMap_lt k))).trans (hregs k), memRel_frame hF hmem,
    (hK gasReg (by decide)).trans hgas⟩

/-! ## The exception path (words 51–58) -/

/-- The exception path's code. -/
def excTail (panicF : BitVec 19) (exitF : BitVec 26) : List ArmInst :=
  [lsrImm (X 17) (X 17) 12#6, lslImm (X 17) (X 17) 12#6, cmpImm (X 17) 16#12 1#1,
   bCond 0b0011#4 panicF,
   movz (X 13) 0 4#16, lsrImm (X 15) (X 14) 0#6, lsrImm (X 14) (X 17) 0#6, bImm exitF]

/-- From `exc` with X17 = q (an address) and X14 = ı: ☇ through the panic stub when q's page base is
    below 2^16, else F at the page base through the exit stub. -/
theorem exc_block {L : Layout} (panicF : BitVec 19) (exitF : BitVec 26) {here panicA exitA : BitVec 64}
    (hP : BitVec.signExtend 64 (panicF ++ 0b00#2) = panicA - (here + BitVec.ofNat 64 (4 * 3)))
    (hE : BitVec.signExtend 64 (exitF ++ 0b00#2) = exitA - (here + BitVec.ofNat 64 (4 * 7)))
    (hpanic : PanicOK L panicA) (hexitS : ExitOK L exitA)
    (hex : ∀ k, k < 8 → here + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr)
    {s : ArmState} (hpc : read_pc s = here) (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (excTail panicF exitF))
    {q i : Nat} (hq : q < 2 ^ 32) (h17 : read_gpr 64 (X 17) s = BitVec.ofNat 64 q)
    (h14 : read_gpr 64 (X 14) s = BitVec.ofNat 64 i)
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory} (hfix : Fixed target L s)
    (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec) :
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s)
        (excExit i gas φ μ (if q < 2 ^ 16 then none else some (4096 * (q / 4096)))) := by
  have hl : (excTail panicF exitF).length = 8 := rfl
  -- X17 := q >>> 12, then <<< 12
  have hw1 := regWrite_regStep s (X 17) (read_gpr 64 (X 17) s >>> (12#6 : BitVec 6).toNat)
  rw [← exec_lsrImm _ _ _ _ (by decide) (by decide)] at hw1
  obtain ⟨T1, G1, O1⟩ := (STrack.start hpc).scratch hasm (by rw [hl]; omega) herr (r := X 17)
    (by decide) (by simpa [excTail] using hw1)
  have hw2 := regWrite_regStep (stepi s) (X 17) (read_gpr 64 (X 17) (stepi s) <<< (12#6 : BitVec 6).toNat)
  rw [← exec_lslImm _ _ _ _ (by decide) (by decide)] at hw2
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by rw [hl]; omega) herr (r := X 17) (by decide)
    (by simpa [excTail] using hw2)
  set pb := 4096 * (q / 4096) with hpb
  have hpbl : pb < 2 ^ 32 := by omega
  have v2 : read_gpr 64 (X 17) (stepi (stepi s)) = BitVec.ofNat 64 pb := by
    rw [G2, G1, h17]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  -- CMP X17, #65536
  obtain ⟨T3, G3, F3⟩ := T2.flag hasm (by rw [hl]; omega) herr
    (by simpa [excTail] using exec_cmpImm (stepi (stepi s)) (X 17) 16#12 1#1)
  have hC : read_flag .C (stepi (stepi (stepi s))) = if pb < 65536 then 0#1 else 1#1 := by
    rw [F3.2.2.2.2.2.1, v2]
    have : (18446744073709486079#64 : BitVec 64) = ~~~(65536#64) := by decide
    rw [this, cmp_c]
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : pb < 2 ^ 64)]
    simp
  have hx4 := exec_bCond (stepi (stepi (stepi s))) 0b0011#4 panicF
  rw [cond_cc, hC] at hx4
  have hpbq : (pb < 65536) = (q < 2 ^ 16) := by apply propext; omega
  have hseg3 : ∀ k, k ≤ 3 → k < 8 := fun k hk => by omega
  have F3' : Frame s (stepi (stepi (stepi s))) := T3.frame
  obtain ⟨fix3, regs3, mem3, gas3⟩ := keepS_inv F3' T3.keep hfix hregs hmem hgas
  by_cases hlow : q < 2 ^ 16
  · -- panic
    have hlow' : pb < 65536 := by omega
    simp only [hlow', if_true, Bool.not_true, decide_true] at hx4
    have hx4' : exec_inst (excTail panicF exitF)[3] (stepi (stepi (stepi s))) =
        write_pc panicA (stepi (stepi (stepi s))) := by
      show exec_inst (bCond 0b0011#4 panicF) _ = _
      rw [hx4, T3.pc, hP, if_pos (by decide), show (0 + 1 + 1 + 1 : Nat) = 3 from rfl,
        BitVec.add_comm, BitVec.sub_add_cancel]
    obtain ⟨S4, P4, G4, K4⟩ := T3.jump hasm (by rw [hl]; omega) herr hx4'
    obtain ⟨fix4, regs4, mem4, gas4⟩ := keepS_inv S4.frame K4 hfix hregs hmem hgas
    obtain ⟨m, hm0, segm, hatm⟩ := hpanic _ gas φ μ P4 fix4 regs4 mem4 gas4
    refine ⟨4 + m, by omega, ?_, ?_⟩
    · refine (seg_straight S4 fun k hk => hex k (by omega)).trans ?_
      rw [S4.1]; exact segm
    · rw [Isa.run_add, S4.1]; simp only [hlow, if_true, excExit]; exact hatm
  · -- fault at the page base
    have hhi : ¬ pb < 65536 := by omega
    simp only [hhi, if_false] at hx4
    obtain ⟨T4, G4⟩ := T3.fall hasm (by rw [hl]; omega) herr (by simpa [excTail] using hx4)
    -- X13 := 4
    obtain ⟨T5, G5, O5⟩ := T4.scratch hasm (by rw [hl]; omega) herr (r := X 13) (by decide)
      (by simpa [excTail] using (regWrite_movz (stepi (stepi (stepi (stepi s)))) (r := X 13)
        (by decide) 0 4#16))
    -- X15 := ı
    have hw6 := regWrite_regStep (stepi (stepi (stepi (stepi (stepi s))))) (X 15)
      (read_gpr 64 (X 14) (stepi (stepi (stepi (stepi (stepi s))))) >>> (0#6 : BitVec 6).toNat)
    rw [← exec_lsrImm _ _ _ _ (by decide) (by decide)] at hw6
    obtain ⟨T6, G6, O6⟩ := T5.scratch hasm (by rw [hl]; omega) herr (r := X 15) (by decide)
      (by simpa [excTail] using hw6)
    -- X14 := page base
    have hw7 := regWrite_regStep (stepi (stepi (stepi (stepi (stepi (stepi s)))))) (X 14)
      (read_gpr 64 (X 17) (stepi (stepi (stepi (stepi (stepi (stepi s)))))) >>> (0#6 : BitVec 6).toNat)
    rw [← exec_lsrImm _ _ _ _ (by decide) (by decide)] at hw7
    obtain ⟨T7, G7, O7⟩ := T6.scratch hasm (by rw [hl]; omega) herr (r := X 14) (by decide)
      (by simpa [excTail] using hw7)
    set s7 := stepi (stepi (stepi (stepi (stepi (stepi (stepi s))))))
    have hx8 : exec_inst (excTail panicF exitF)[7] s7 = write_pc exitA s7 := by
      show exec_inst (bImm exitF) s7 = _
      rw [exec_bImm, T7.pc, hE, show (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 7 from rfl,
        BitVec.add_comm, BitVec.sub_add_cancel]
    obtain ⟨S8, P8, G8, K8⟩ := T7.jump hasm (by rw [hl]; omega) herr hx8
    obtain ⟨fix8, regs8, mem8, gas8⟩ := keepS_inv S8.frame K8 hfix hregs hmem hgas
    have x13 : read_gpr 64 (X 13) (stepi s7) = 4#64 := by
      rw [G8, O7 _ (by decide), O6 _ (by decide), G5]; try decide
    have x15 : read_gpr 64 (X 15) (stepi s7) = BitVec.ofNat 64 i := by
      rw [G8, O7 _ (by decide), G6, O5 _ (by decide), G4, G3, O2 _ (by decide), O1 _ (by decide), h14]
    have x14 : read_gpr 64 (X 14) (stepi s7) = BitVec.ofNat 64 pb := by
      rw [G8, G7, O6 _ (by decide), O5 _ (by decide), G4, G3, v2]
    obtain ⟨m, hm0, segm, hatm⟩ := hexitS _ ⟨.fault (UInt64.ofNat pb), i, gas, true, φ, μ⟩ P8 fix8
      regs8 mem8 gas8 (by rw [x13]; rfl)
      (by rw [x14]; simp [statusWords]; rfl) x15 rfl
    refine ⟨8 + m, by omega, ?_, ?_⟩
    · refine (seg_straight S8 fun k hk => hex k (by omega)).trans ?_
      rw [S8.1]; exact segm
    · rw [Isa.run_add, S8.1]; simp only [hlow, if_false, excExit]; exact hatm

/-! ## The load loop (words 25–30 of the stub) -/

/-- The load loop and its `RET`. -/
def loadLoop : List ArmInst :=
  [subImmW (X 16) (X 16) 1#12, addRegW (X 17) (X 13) (X 16),
   ldstReg 0#2 1#2 (X 17) memBaseReg (X 17), orrLsl (X 15) (X 17) (X 15) 8#6,
   cbnzW (X 16) (off19 29 25), retReg linkReg]

theorem off19_back : BitVec.signExtend 64 (off19 29 25 ++ 0b00#2) = BitVec.ofInt 64 (-16) := by decide

theorem or_shift_add (b v : Nat) (hb : b < 256) (hv : v < 2 ^ 56) :
    BitVec.ofNat 64 b ||| BitVec.ofNat 64 v <<< 8 = BitVec.ofNat 64 (b + 256 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b + 256 * v < 2 ^ 64), Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b < 2 ^ 8), Nat.shiftLeft_eq]
  omega

theorem decodeLE_readN_lt' (μ : PVM.Memory) (a k : Nat) :
    PVM.Num.decodeLE (μ.readN a k) < 2 ^ (8 * k) := Spec.Pvm.decodeLE_readN_lt μ a k

/-- **The load loop**, from X16 = r (1 ≤ r ≤ n ≤ 8) with the top `n − r` octets loaded:
    after `5r` steps it is at the `RET` with all `n` octets of μ at a (mod 2^32) in X15. -/
theorem load_loop {L : Layout} {μ : PVM.Memory} {Lp : BitVec 64} {n a : Nat} (hn : n ≤ 8)
    (ha : a < 2 ^ 32) (hex : ∀ k, k < 5 → Lp + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∀ r, 1 ≤ r → r ≤ n → ∀ s : ArmState, read_pc s = Lp → read_err s = StateError.None →
      AsmAt s Lp loadLoop → Fixed target L s → MemRel target L s μ →
      read_gpr 64 (X 16) s = BitVec.ofNat 64 r → read_gpr 64 (X 13) s = BitVec.ofNat 64 a →
      read_gpr 64 (X 15) s = BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN (a + r) (n - r))) →
      Segment target L s (5 * r) ∧ Frame s (target.isa.run (5 * r) s) ∧
        KeepS s (target.isa.run (5 * r) s) ∧
        read_pc (target.isa.run (5 * r) s) = Lp + BitVec.ofNat 64 (4 * 5) ∧
        read_gpr 64 (X 13) (target.isa.run (5 * r) s) = BitVec.ofNat 64 a ∧
        read_gpr 64 (X 15) (target.isa.run (5 * r) s) =
          BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN a n)) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ hrn s hpc herr hasm hfix hmem h16 h13 h15
    have hl : loadLoop.length = 6 := rfl
    -- X16 := r
    have hw1 := regWrite_regStep s (X 16) ((read_gpr 32 (X 16) s - (1#12 : BitVec 12).setWidth 32).setWidth 64)
    rw [← exec_subImmW _ _ _ _ (by decide)] at hw1
    obtain ⟨T1, G1, O1⟩ := (STrack.start hpc).scratch hasm (by rw [hl]; omega) herr (r := X 16)
      (by decide) (by simpa [loadLoop] using hw1)
    have v16 : read_gpr 64 (X 16) (stepi s) = BitVec.ofNat 64 r := by
      rw [G1, read_gpr32, h16]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    -- X17 := (a + r) mod 2^32
    have hw2 := regWrite_regStep (stepi s) (X 17)
      ((read_gpr 32 (X 13) (stepi s) + read_gpr 32 (X 16) (stepi s)).setWidth 64)
    rw [← exec_addRegW _ _ _ _ (by decide) (by decide) (by decide)] at hw2
    obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by rw [hl]; omega) herr (r := X 17) (by decide)
      (by simpa [loadLoop] using hw2)
    have v17 : read_gpr 64 (X 17) (stepi (stepi s)) = BitVec.ofNat 64 ((a + r) % 2 ^ 32) := by
      rw [G2, read_gpr32, read_gpr32, v16, O1 _ (by decide), h13]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
    -- X17 := μ[a + r]
    have hw3 := regWrite_gpr_pc (stepi (stepi s)) (X 17)
      ((read_mem_bytes 1 (read_gpr 64 memBaseReg (stepi (stepi s)) +
        read_gpr 64 (X 17) (stepi (stepi s))) (stepi (stepi s))).setWidth 64)
    rw [read_pc_write_gpr] at hw3
    obtain ⟨T3, G3, O3⟩ := T2.scratch hasm (by rw [hl]; omega) herr (r := X 17) (by decide)
      (by show RegWrite _ (exec_inst (ldstReg 0#2 1#2 (X 17) memBaseReg (X 17)) _) _ _
          rw [exec_ldrbReg _ _ _ _ (by decide) (by decide) (by decide)]; exact hw3)
    have hB : read_gpr 64 memBaseReg (stepi (stepi s)) = L.memBase := by
      rw [O2 _ (by decide), O1 _ (by decide)]; exact hfix.2.2.1
    have hbyte : read_gpr 64 (X 17) (stepi (stepi (stepi s))) =
        BitVec.ofNat 64 (μ.read (a + r)).toNat := by
      rw [G3, hB, v17, read_mem_bytes_one]
      have := hmem.1 ((a + r) % 2 ^ 32) (Nat.mod_lt _ (by decide))
      simp only [target, isa] at this
      rw [T2.frame.2.1, this, Spec.Pvm.read_mod]
      apply BitVec.eq_of_toNat_eq; simp
    -- X15 := byte | X15 << 8
    have hw4 := exec_orrLsl (stepi (stepi (stepi s))) (X 15) (X 17) (X 15) 8#6 (by decide) (by decide)
      (by decide)
    obtain ⟨T4, G4, O4⟩ := T3.scratch hasm (by rw [hl]; omega) herr (r := X 15) (by decide)
      (by simpa [loadLoop] using (hw4 ▸ regWrite_regStep _ _ _))
    have hlt := decodeLE_readN_lt' μ (a + (r + 1)) (n - (r + 1))
    have v15 : read_gpr 64 (X 15) (stepi (stepi (stepi (stepi s)))) =
        BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN (a + r) (n - r))) := by
      rw [G4, hbyte, O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h15]
      simp only [show (8#6 : BitVec 6).toNat = 8 from rfl]
      rw [or_shift_add _ _ (μ.read (a + r)).toNat_lt
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [show n - r = (n - (r + 1)) + 1 by omega, Spec.Pvm.readN_succ, Spec.Pvm.decodeLE_cons,
        show a + r + 1 = a + (r + 1) by omega]
    set s4 := stepi (stepi (stepi (stepi s)))
    have herr4 : read_err s4 = StateError.None := T4.frame.2.2.trans herr
    have hx5 := exec_cbnzW s4 (X 16) (off19 29 25) (by decide)
    have w16 : read_gpr 32 (X 16) s4 = BitVec.ofNat 32 r := by
      rw [read_gpr32, O4 _ (by decide), O3 _ (by decide), O2 _ (by decide), v16]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [w16, off19_back, T4.pc] at hx5
    by_cases hr0 : r = 0
    · -- the last octet: fall through to the RET
      subst hr0
      rw [if_pos (by decide)] at hx5
      obtain ⟨T5, G5⟩ := T4.fall hasm (by rw [hl]; omega) herr (by simpa [loadLoop, T4.pc] using hx5)
      refine ⟨seg_straight T5.straight fun k hk => hex k hk, T5.frame, T5.keep, T5.pc, ?_, ?_⟩
      · rw [T5.run, G5, O4 _ (by decide), O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h13]
      · rw [T5.run, G5, v15]; simp
    · -- back to the loop head
      have hne : ¬ BitVec.ofNat 32 r = 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp only [hne, if_false] at hx5
      have hx5' : exec_inst loadLoop[4] s4 = write_pc Lp s4 := by
        show exec_inst (cbnzW (X 16) (off19 29 25)) s4 = _
        rw [hx5]
        have h0 : BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1 + 1)) + BitVec.ofInt 64 (-16) = 0 := by decide
        rw [BitVec.add_assoc, h0]; simp
      obtain ⟨S5, P5, G5, K5⟩ := T4.jump hasm (by rw [hl]; omega) herr hx5'
      set s5 := stepi s4
      have hF5 : Frame s s5 := S5.frame
      have fix5 : Fixed target L s5 := fixed_frame hF5 (fun q h1 _ => K5 q (.inr (by omega))) hfix
      have mem5 : MemRel target L s5 μ := memRel_frame hF5 hmem
      have h16' : read_gpr 64 (X 16) s5 = BitVec.ofNat 64 r := by
        rw [G5, O4 _ (by decide), O3 _ (by decide), O2 _ (by decide), v16]
      have h13' : read_gpr 64 (X 13) s5 = BitVec.ofNat 64 a := by
        rw [G5, O4 _ (by decide), O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h13]
      have h15' : read_gpr 64 (X 15) s5 =
          BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN (a + r) (n - r))) := by rw [G5, v15]
      obtain ⟨segr, Fr, Kr, Pr, Ar, Vr⟩ := ih (by omega) (by omega) s5 P5 (hF5.2.2.trans herr)
        (AsmAt.of_frame hF5 hasm) fix5 mem5 h16' h13' h15'
      have hrun : target.isa.run (5 * (r + 1)) s = target.isa.run (5 * r) s5 := by
        rw [show 5 * (r + 1) = 5 + 5 * r by ring, Isa.run_add, S5.1]
      rw [hrun]
      refine ⟨?_, hF5.trans Fr, fun q hq => (Kr q hq).trans (K5 q hq), Pr, Ar, Vr⟩
      rw [show 5 * (r + 1) = 5 + 5 * r by ring]
      exact (seg_straight S5 fun k hk => hex k hk).trans (S5.1 ▸ segr)

/-! ## The store loop (words 41–46 of the stub) -/

/-- The store loop and its `RET`. -/
def storeLoop : List ArmInst :=
  [ldstReg 0#2 0#2 (X 15) memBaseReg (X 13), addImmW (X 13) (X 13) 1#12,
   lsrImm (X 15) (X 15) 8#6, subImmW (X 16) (X 16) 1#12, cbnzW (X 16) (off19 45 41),
   retReg linkReg]

/-- One octet stored at (a + j) mod 2^32 is jam-lean's `writeN` one octet further. -/
theorem memRel_store_octet (L : Layout) (hd : LayoutDisjoint L) (s : ArmState) (μ : PVM.Memory)
    (a j : Nat) (v : BitVec 64) (hm : MemRel target L s (μ.writeN a (PVM.Num.encodeLE j v.toNat))) :
    MemRel target L
      (write_mem_bytes 1 (L.memBase + BitVec.ofNat 64 ((a + j) % 2 ^ 32))
        ((v >>> (8 * j)).setWidth (1 * 8)) s)
      (μ.writeN a (PVM.Num.encodeLE (j + 1) v.toNat)) := by
  have h := memRel_store L hd 1 s _ ((a + j) % 2 ^ 32) ((v >>> (8 * j)).setWidth (1 * 8)) hm
    (by have := Nat.mod_lt (a + j) (show 0 < 2 ^ 32 by decide); omega)
  rw [encodeLE_succ_right, writeN_append, length_encodeLE]
  convert h using 1
  rw [Spec.Pvm.encodeLE_succ, Spec.Pvm.encodeLE_zero, Spec.Pvm.writeN_cons, Spec.Pvm.writeN_nil,
    Spec.Pvm.writeN_cons, Spec.Pvm.writeN_nil, ← Spec.Pvm.write_mod _ (a + j)]
  congr 2
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem add4_one' (a : BitVec 64) (k : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem off19_back45 : BitVec.signExtend 64 (off19 45 41 ++ 0b00#2) = BitVec.ofInt 64 (-16) := by
  decide

/-- **The store loop**, from X16 = r (1 ≤ r ≤ n ≤ 8) with `j = n − r` octets stored: after `5r`
    steps it is at the `RET` and the region represents `μ.writeN a (ℰ_n v)`. -/
theorem store_loop {L : Layout} (hd : LayoutDisjoint L) {μ : PVM.Memory} {Lq : BitVec 64}
    {n a : Nat} (hn : n ≤ 8) (ha : a < 2 ^ 32) (v : BitVec 64)
    (hex : ∀ k, k < 5 → Lq + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    ∀ r, 1 ≤ r → r ≤ n → ∀ s : ArmState, read_pc s = Lq → read_err s = StateError.None →
      AsmAt s Lq storeLoop → Fixed target L s →
      read_gpr 64 (X 16) s = BitVec.ofNat 64 r →
      read_gpr 64 (X 13) s = BitVec.ofNat 64 ((a + (n - r)) % 2 ^ 32) →
      read_gpr 64 (X 15) s = v >>> (8 * (n - r)) →
      MemRel target L s (μ.writeN a (PVM.Num.encodeLE (n - r) v.toNat)) →
      Segment target L s (5 * r) ∧
        (∀ x, fetch_inst x (target.isa.run (5 * r) s) = fetch_inst x s) ∧
        KeepS s (target.isa.run (5 * r) s) ∧ Fixed target L (target.isa.run (5 * r) s) ∧
        read_err (target.isa.run (5 * r) s) = StateError.None ∧
        read_pc (target.isa.run (5 * r) s) = Lq + BitVec.ofNat 64 (4 * 5) ∧
        MemRel target L (target.isa.run (5 * r) s) (μ.writeN a (PVM.Num.encodeLE n v.toNat)) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ hrn s hpc herr hasm hfix h16 h13 h15 hmem
    set j := n - (r + 1) with hj
    have hl : storeLoop.length = 6 := rfl
    -- STRB W15, [X20, X13]
    have hB : read_gpr 64 memBaseReg s + read_gpr 64 (X 13) s =
        L.memBase + BitVec.ofNat 64 ((a + j) % 2 ^ 32) := by
      rw [h13]; congr 1; exact hfix.2.2.1
    have hs1 : stepi s = write_pc (read_pc s + 4#64) (write_mem_bytes 1
        (L.memBase + BitVec.ofNat 64 ((a + j) % 2 ^ 32)) ((v >>> (8 * j)).setWidth (1 * 8)) s) := by
      rw [step_asm hasm hpc herr]
      have := exec_store 1 (by decide) s (X 15) memBaseReg (X 13) (by decide) (by decide) (by decide)
      simp only [sizeOf] at this
      rw [this, hB, h15]
    have haj : (a + j) % 2 ^ 32 + 1 ≤ 2 ^ 32 := by
      have := Nat.mod_lt (a + j) (show 0 < 2 ^ 32 by decide); omega
    have hg1 : ∀ q, read_gpr 64 q (stepi s) = read_gpr 64 q s := fun q => by
      rw [hs1, read_gpr_write_pc]; simp only [read_gpr, r_of_write_mem_bytes]
    have hf1 : ∀ x, fetch_inst x (stepi s) = fetch_inst x s := fun x => by
      rw [hs1]; simp only [write_pc, fetch_inst_of_w, fetch_inst_of_write_mem_bytes]
    have herr1 : read_err (stepi s) = StateError.None := by
      rw [hs1, read_err_write_pc]; simp only [read_err, r_of_write_mem_bytes]; exact herr
    have hpc1 : read_pc (stepi s) = Lq + 4#64 := by rw [hs1, read_pc_write_pc, hpc]
    have fix1 : Fixed target L (stepi s) := by rw [hs1]; exact fixed_store L hd 1 _ haj _ s _ hfix
    have mem1 : MemRel target L (stepi s) (μ.writeN a (PVM.Num.encodeLE (j + 1) v.toNat)) := by
      rw [hs1]; exact memRel_frame (Frame.write_pc _ _) (memRel_store_octet L hd s μ a j v hmem)
    have seg1 : Segment target L s 1 := seg_one (by rw [hpc]; simpa using hex 0 (by omega))
      (fun x hx => by
        rw [hs1]; simp only [write_pc, read_mem_of_w]
        exact read_mem_store_outside L 1 _ haj _ s x (fun h => hx (.inl h)))
    -- the rest of the iteration, straight from stepi s
    have hasm1 : AsmAt (stepi s) (Lq + 4#64) storeLoop.tail := AsmAt.of_fetch hf1 hasm.tail
    have hl1 : storeLoop.tail.length = 5 := rfl
    -- X13 := (a + j + 1) mod 2^32
    have hw2 := regWrite_regStep (stepi s) (X 13)
      ((read_gpr 32 (X 13) (stepi s) + (1#12 : BitVec 12).setWidth 32).setWidth 64)
    rw [← exec_addImmW _ _ _ _ (by decide)] at hw2
    obtain ⟨T2, G2, O2⟩ := (STrack.start hpc1).scratch hasm1 (by rw [hl1]; omega) herr1 (r := X 13)
      (by decide) (by simpa [storeLoop] using hw2)
    -- X15 := X15 >>> 8
    have hw3 := regWrite_regStep (stepi (stepi s)) (X 15)
      (read_gpr 64 (X 15) (stepi (stepi s)) >>> (8#6 : BitVec 6).toNat)
    rw [← exec_lsrImm _ _ _ _ (by decide) (by decide)] at hw3
    obtain ⟨T3, G3, O3⟩ := T2.scratch hasm1 (by rw [hl1]; omega) herr1 (r := X 15) (by decide)
      (by simpa [storeLoop] using hw3)
    -- X16 := r
    have hw4 := regWrite_regStep (stepi (stepi (stepi s))) (X 16)
      ((read_gpr 32 (X 16) (stepi (stepi (stepi s))) - (1#12 : BitVec 12).setWidth 32).setWidth 64)
    rw [← exec_subImmW _ _ _ _ (by decide)] at hw4
    obtain ⟨T4, G4, O4⟩ := T3.scratch hasm1 (by rw [hl1]; omega) herr1 (r := X 16) (by decide)
      (by simpa [storeLoop] using hw4)
    set s4 := stepi (stepi (stepi (stepi s)))
    have v16 : read_gpr 64 (X 16) s4 = BitVec.ofNat 64 r := by
      rw [G4, read_gpr32, O3 _ (by decide), O2 _ (by decide), hg1, h16]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have v13 : read_gpr 64 (X 13) s4 = BitVec.ofNat 64 ((a + (n - r)) % 2 ^ 32) := by
      rw [O4 _ (by decide), O3 _ (by decide), G2, read_gpr32, hg1, h13]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    have v15 : read_gpr 64 (X 15) s4 = v >>> (8 * (n - r)) := by
      rw [O4 _ (by decide), G3, O2 _ (by decide), hg1, h15, show 8 * (n - r) = 8 * j + 8 by omega]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← Nat.pow_add]
    have hx5 := exec_cbnzW s4 (X 16) (off19 45 41) (by decide)
    have w16 : read_gpr 32 (X 16) s4 = BitVec.ofNat 32 r := by
      rw [read_gpr32, v16]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [w16, off19_back45, T4.pc] at hx5
    have hrun1 : ∀ m, target.isa.run (1 + m) s = target.isa.run m (stepi s) := fun m => by
      rw [Isa.run_add]; rfl
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos (by decide)] at hx5
      obtain ⟨T5, G5⟩ := T4.fall hasm1 (by rw [hl1]; omega) herr1
        (by simpa [storeLoop, T4.pc] using hx5)
      have hrun : target.isa.run (5 * (0 + 1)) s = target.isa.run 4 (stepi s) := hrun1 4
      rw [hrun, T5.run]
      have hF := T5.frame
      refine ⟨?_, fun x => (hF.1 x).trans (hf1 x), fun q hq => ((T5.keep q hq).trans (hg1 q)),
        fixed_frame hF (fun q h1 _ => T5.keep q (.inr (by omega))) fix1, hF.2.2.trans herr1, ?_,
        ?_⟩
      · rw [show 5 * (0 + 1) = 1 + 4 by rfl]
        refine seg1.trans ?_
        rw [show target.isa.run 1 s = stepi s from rfl]
        refine seg_straight T5.straight fun k hk => ?_
        rw [add4_one']; exact hex (k + 1) (by omega)
      · rw [T5.pc]
        rw [BitVec.add_assoc]; congr 1
      · have := memRel_frame hF mem1
        rwa [show j + 1 = n by omega] at this
    · have hne : ¬ BitVec.ofNat 32 r = 0#32 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [if_neg hne] at hx5
      have hx5' : exec_inst storeLoop.tail[3] s4 = write_pc Lq s4 := by
        show exec_inst (cbnzW (X 16) (off19 45 41)) s4 = _
        rw [hx5]
        have h0 : (4#64 : BitVec 64) + BitVec.ofNat 64 (4 * (0 + 1 + 1 + 1)) + BitVec.ofInt 64 (-16) = 0 := by
          decide
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc 4#64, h0]; simp
      obtain ⟨S5, P5, G5, K5⟩ := T4.jump hasm1 (by rw [hl1]; omega) herr1 hx5'
      set s5 := stepi s4
      have hF5 := S5.frame
      have fix5 : Fixed target L s5 := fixed_frame hF5 (fun q h1 _ => K5 q (.inr (by omega))) fix1
      have mem5 : MemRel target L s5 (μ.writeN a (PVM.Num.encodeLE (n - r) v.toNat)) := by
        have := memRel_frame hF5 mem1; rwa [show j + 1 = n - r by omega] at this
      obtain ⟨segr, Fr, Kr, fixr, errr, Pr, Mr⟩ := ih (by omega) (by omega) s5 P5
        (hF5.2.2.trans herr1) (AsmAt.of_fetch (fun x => (hF5.1 x).trans (hf1 x)) hasm) fix5
        (by rw [G5, v16]) (by rw [G5, v13]) (by rw [G5, v15]) mem5
      have hrun : target.isa.run (5 * (r + 1)) s = target.isa.run (5 * r) s5 := by
        rw [show 5 * (r + 1) = 1 + (4 + 5 * r) by ring, hrun1, Isa.run_add, S5.1]
      rw [hrun]
      refine ⟨?_, fun x => (Fr x).trans ((hF5.1 x).trans (hf1 x)),
        fun q hq => (Kr q hq).trans ((K5 q hq).trans (hg1 q)), fixr, errr, Pr, Mr⟩
      rw [show 5 * (r + 1) = 1 + (4 + 5 * r) by ring]
      refine seg1.trans ?_
      rw [show target.isa.run 1 s = stepi s from rfl]
      refine (seg_straight S5 fun k hk => ?_).trans (S5.1 ▸ segr)
      rw [add4_one']; exact hex (k + 1) (by omega)

/-! ## The stub's page checks -/

/-- X17 := perm[src >> 12]; branch by `off` if the page does not allow the access. -/
def chkCode (w : Bool) (src : BitVec 5) (off : BitVec 19) : List ArmInst :=
  [lsrImm (X 17) src 12#6, ldstReg 0#2 1#2 (X 17) permBaseReg (X 17)] ++
  (if w then [cmpImm (X 17) 2#12 0#1, bCond 0b0001#4 off] else [cbzW (X 17) off])

theorem commonR_eq : commonR = chkCode false (X 13) (off19 18 50) ++
    [addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12] ++
    chkCode false (X 17) (off19 23 47) ++ [movz (X 15) 0 0#16] ++ loadLoop := rfl

theorem commonW_eq : commonW = chkCode true (X 13) (off19 34 50) ++
    [addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12] ++
    chkCode true (X 17) (off19 40 47) ++ storeLoop := rfl

/-- The page check of the address in `src` (= q < 2^32): falls through when the page allows the
    access, else branches to `here + 4·(len − 1) + off`. Only X17 and the flags change. -/
theorem chk_block (w : Bool) {src : BitVec 5} (hsrc : 13 ≤ src.toNat ∧ src.toNat < 18)
    (off : BitVec 19) {L : Layout} {μ : PVM.Memory} {s : ArmState} {here : BitVec 64}
    (hpc : read_pc s = here) (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (chkCode w src off)) (hfix : Fixed target L s)
    (hmem : MemRel target L s μ) {q : Nat} (hq : q < 2 ^ 32)
    (hv : read_gpr 64 src s = BitVec.ofNat 64 q) :
    let m := (chkCode w src off).length
    Straight s here m (target.isa.run m s) ∧ KeepS s (target.isa.run m s) ∧
      (∀ r, r ≠ X 17 → read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s) ∧
      read_pc (target.isa.run m s) =
        if Spec.Pvm.accessible μ w q then here + BitVec.ofNat 64 (4 * m)
        else here + BitVec.ofNat 64 (4 * (m - 1)) + (off ++ 0b00#2).signExtend 64 := by
  intro m
  have hsrc31 : src ≠ 31#5 := fun e => by subst e; simp at hsrc
  have hw1 : RegWrite s (exec_inst (lsrImm (X 17) src 12#6) s) (X 17)
      (read_gpr 64 src s >>> (12#6 : BitVec 6).toNat) := by
    rw [exec_lsrImm _ _ _ _ (by decide) hsrc31]; exact regWrite_regStep _ _ _
  obtain ⟨T1, G1, O1⟩ := (STrack.start hpc).scratch hasm (by cases w <;> simp [chkCode]) herr
    (r := X 17) (by decide) (by simpa [chkCode] using hw1)
  have v1 : read_gpr 64 (X 17) (stepi s) = BitVec.ofNat 64 (q / 4096) := by
    rw [G1, hv]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hp : q / 4096 < numPages := by simp [numPages]; omega
  have hw2 := regWrite_gpr_pc (stepi s) (X 17)
    ((read_mem_bytes 1 (read_gpr 64 permBaseReg (stepi s) + read_gpr 64 (X 17) (stepi s))
      (stepi s)).setWidth 64)
  rw [read_pc_write_gpr] at hw2
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by cases w <;> simp [chkCode]) herr (r := X 17)
    (by decide) (by
      show RegWrite _ (exec_inst (ldstReg 0#2 1#2 (X 17) permBaseReg (X 17)) _) _ _
      rw [exec_ldrbReg _ _ _ _ (by decide) (by decide) (by decide)]; exact hw2)
  have hT : read_gpr 64 permBaseReg (stepi s) = L.permBase := by
    rw [O1 _ (by decide)]; exact hfix.2.2.2.1
  have v2 : read_gpr 64 (X 17) (stepi (stepi s)) =
      (permByte (μ.pages.get? (q / 4096))).setWidth 64 := by
    rw [G2, hT, v1, read_mem_bytes_one]
    have := hmem.2 (q / 4096) hp
    simp only [target, isa] at this
    rw [T1.frame.2.1, this]
  have hO : ∀ r, r ≠ X 17 → read_gpr 64 r (stepi (stepi s)) = read_gpr 64 r s := fun r hr => by
    rw [O2 r hr, O1 r hr]
  have hacc := accessible_permByte μ w q
  cases w
  · have hm : m = 3 := by simp [m, chkCode]
    simp only [Bool.false_eq_true, if_false] at hacc
    have hx3 := exec_cbzW (stepi (stepi s)) (X 17) off (by decide)
    have hz : read_gpr 32 (X 17) (stepi (stepi s)) = 0#32 ↔
        permByte (μ.pages.get? (q / 4096)) = 0#8 := by
      rw [read_gpr32, v2]; constructor <;> intro h
      · apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
        have hl := (permByte (μ.pages.get? (q / 4096))).isLt
        simp at this ⊢; omega
      · rw [h]; rfl
    have hrun : target.isa.run m s = stepi (stepi (stepi s)) := by rw [hm]; rfl
    rw [hrun, hm, hacc]
    by_cases hb : permByte (μ.pages.get? (q / 4096)) = 0#8
    · rw [if_pos (hz.mpr hb)] at hx3
      obtain ⟨S3, P3, G3, K3⟩ := T2.jump hasm (by simp [chkCode]) herr (by simpa [chkCode] using hx3)
      refine ⟨S3, K3, fun r hr => (G3 r).trans (hO r hr), ?_⟩
      rw [P3, T2.pc, if_neg (by simpa using hb)]
    · rw [if_neg (fun h => hb (hz.mp h))] at hx3
      obtain ⟨T3, G3⟩ := T2.fall hasm (by simp [chkCode]) herr (by simpa [chkCode] using hx3)
      refine ⟨T3.straight, T3.keep, fun r hr => (G3 r).trans (hO r hr), ?_⟩
      rw [T3.pc, if_pos (by simpa using hb)]
  · have hm : m = 4 := by simp [m, chkCode]
    simp only [if_true] at hacc
    obtain ⟨T3, G3, F3⟩ := T2.flag hasm (by simp [chkCode]) herr
      (by simpa [chkCode] using exec_cmpImm (stepi (stepi s)) (X 17) 2#12 0#1)
    have hZ : read_flag .Z (stepi (stepi (stepi s))) =
        if permByte (μ.pages.get? (q / 4096)) = 2#8 then 1#1 else 0#1 := by
      rw [F3.2.2.2.2.1, v2]
      have : (18446744073709551613#64 : BitVec 64) = ~~~(2#64) := by decide
      simp only [this, cmp_z]
      have hiff : (BitVec.setWidth 64 (permByte (μ.pages.get? (q / 4096))) = 2#64) ↔
          permByte (μ.pages.get? (q / 4096)) = 2#8 := by
        constructor <;> intro h
        · apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
          have hl := (permByte (μ.pages.get? (q / 4096))).isLt
          simp at this ⊢; omega
        · rw [h]; rfl
      by_cases hb : permByte (μ.pages.get? (q / 4096)) = 2#8
      · rw [if_pos (hiff.mpr hb), if_pos hb]
      · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
    have hx4 := exec_bCond (stepi (stepi (stepi s))) 0b0001#4 off
    rw [cond_ne, hZ] at hx4
    have hrun : target.isa.run m s = stepi (stepi (stepi (stepi s))) := by rw [hm]; rfl
    rw [hrun, hm, hacc]
    by_cases hb : permByte (μ.pages.get? (q / 4096)) = 2#8
    · simp only [hb, if_true] at hx4
      obtain ⟨T4, G4⟩ := T3.fall hasm (by simp [chkCode]) herr (by simpa [chkCode] using hx4)
      refine ⟨T4.straight, T4.keep, fun r hr => (G4 r).trans ((G3 r).trans (hO r hr)), ?_⟩
      rw [T4.pc, if_pos (by simpa using hb)]
    · simp only [hb, if_false] at hx4
      obtain ⟨S4, P4, G4, K4⟩ := T3.jump hasm (by simp [chkCode]) herr (by simpa [chkCode] using hx4)
      refine ⟨S4, K4, fun r hr => (G4 r).trans ((G3 r).trans (hO r hr)), ?_⟩
      rw [P4, T3.pc, if_neg (by simpa using hb)]

/-! ## Entries -/

theorem AsmAt.drop {s : ArmState} {a : BitVec 64} {xs : List ArmInst} (h : AsmAt s a xs) (k : Nat) :
    AsmAt s (a + BitVec.ofNat 64 (4 * k)) (xs.drop k) := by
  intro m hm
  simp only [List.length_drop] at hm
  obtain ⟨w, hw, hd⟩ := h (k + m) (by omega)
  refine ⟨w, ?_, by simpa using hd⟩
  rw [BitVec.add_assoc, ← hw]; congr 2
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The common part an entry jumps to. -/
def commonAt (w : Bool) : Nat := if w then 31 else 16

theorem AsmAt.pick {s : ArmState} {a : BitVec 64} {xs ys : List ArmInst} (h : AsmAt s a xs)
    (k : Nat) (hk : k + ys.length ≤ xs.length)
    (hy : ∀ i (hi : i < ys.length), xs[k + i]'(by omega) = ys[i]) :
    AsmAt s (a + BitVec.ofNat 64 (4 * k)) ys := by
  intro m hm
  obtain ⟨w, hw, hd⟩ := h (k + m) (by omega)
  refine ⟨w, ?_, by rw [← hy m hm]; exact hd⟩
  rw [BitVec.add_assoc, ← hw]; congr 2
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- An entry: X16 := n, then on to `common_w`. Only X16 changes. -/
theorem entry_block (n : Nat) (w : Bool) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (panicF : BitVec 19) (exitF : BitVec 26) {S : BitVec 64} {s : ArmState}
    (hasm : AsmAt s S (slowStub panicF exitF)) (hpc : read_pc s = slowEntryAt S n w)
    (herr : read_err s = StateError.None) :
    Straight s (slowEntryAt S n w) 2 (target.isa.run 2 s) ∧
      read_pc (target.isa.run 2 s) = S + BitVec.ofNat 64 (4 * commonAt w) ∧
      read_gpr 64 (X 16) (target.isa.run 2 s) = BitVec.ofNat 64 n ∧
      (∀ r, r ≠ X 16 → read_gpr 64 r (target.isa.run 2 s) = read_gpr 64 r s) := by
  have hj : slowEntryAt S n w = S + BitVec.ofNat 64 (4 * (2 * slowIndex n w)) := by
    simp only [slowEntryAt]; congr 2; omega
  have ha : AsmAt s (slowEntryAt S n w) [movz (X 16) 0 (BitVec.ofNat 16 n),
      bImm (off26 (2 * slowIndex n w + 1) (commonAt w))] := by
    rw [hj]
    refine AsmAt.pick hasm _ (by rw [slowStub_length]; rcases hn with rfl | rfl | rfl | rfl <;>
      cases w <;> decide) ?_
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rcases hn with rfl | rfl | rfl | rfl <;> cases w <;> (interval_cases i <;> rfl)
  -- MOVZ X16, #n
  have hw1 := regWrite_movz s (r := X 16) (by decide) 0 (BitVec.ofNat 16 n)
  have hs1 : stepi s = exec_inst (movz (X 16) 0 (BitVec.ofNat 16 n)) s := step_asm ha hpc herr
  rw [← hs1] at hw1
  have S1 := (Straight.zero hpc).snoc (by simp [hpc]) hw1.1
  have hpc1 : read_pc (stepi s) = slowEntryAt S n w + 4#64 := by rw [hw1.2.1, hpc]
  -- B common
  have hs2 : stepi (stepi s) = write_pc (read_pc (stepi s) +
      (off26 (2 * slowIndex n w + 1) (commonAt w) ++ 0b00#2).signExtend 64) (stepi s) := by
    rw [step_asm (AsmAt.of_frame hw1.1 ha.tail) hpc1 (hw1.1.2.2.trans herr), exec_bImm]
  have S2 := S1.snoc (by rw [hpc1]; try simp) (hs2 ▸ Frame.write_pc _ _)
  have hrun : target.isa.run 2 s = stepi (stepi s) := rfl
  rw [hrun]
  refine ⟨S2, ?_, ?_, fun r hr => ?_⟩
  · rw [hs2, read_pc_write_pc, hpc1, hj]
    rcases hn with rfl | rfl | rfl | rfl <;> cases w <;>
      (simp only [commonAt, slowIndex, off26]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1)
  · rw [hs2, read_gpr_write_pc, hw1.2.2, if_pos rfl]
    apply BitVec.eq_of_toNat_eq
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  · rw [hs2, read_gpr_write_pc, hw1.2.2, if_neg hr]

/-! ## From a failed check to the exits -/

/-- ε^μ as the stub computes it: the exception of the first bad page's address. -/
def excOf (q : Nat) : Option Nat := if q < 2 ^ 16 then none else some (4096 * (q / 4096))

theorem accessExc_stub (μ : PVM.Memory) (w : Bool) (a n : Nat) (ha : a < 2 ^ 32) (hn0 : 0 < n)
    (hn : n ≤ 4096) :
    accessExc μ w a n =
      if Spec.Pvm.accessible μ w a = false then some (excOf a)
      else if Spec.Pvm.accessible μ w ((a + n - 1) % 2 ^ 32) = false then
        some (excOf ((a + n - 1) % 2 ^ 32))
      else none := by
  rw [accessExc_twoPage μ w a n hn0 hn, Nat.mod_eq_of_lt ha]
  simp only [Spec.Pvm.exceptionAt, excOf]
  split
  · split <;> rfl
  · split
    · congr 1
      have h1 : 4096 * ((a + n - 1) % 2 ^ 32 / 4096) / 4096 = (a + n - 1) % 2 ^ 32 / 4096 := by omega
      by_cases hl : (a + n - 1) % 2 ^ 32 < 2 ^ 16
      · rw [if_pos (by omega), if_pos hl]
      · rw [if_neg (by omega), if_neg hl, h1]
    · rfl

/-- The layout facts the stub's proof uses. -/
structure StubFacts (L : Layout) (S : BitVec 64) (panicF : BitVec 19) (exitF : BitVec 26)
    (panicA exitA : BitVec 64) : Prop where
  code : ∀ s, Fixed target L s → AsmAt s S (slowStub panicF exitF)
  hP : BitVec.signExtend 64 (panicF ++ 0b00#2) = panicA - (S + BitVec.ofNat 64 (4 * 51) +
    BitVec.ofNat 64 (4 * 3))
  hE : BitVec.signExtend 64 (exitF ++ 0b00#2) = exitA - (S + BitVec.ofNat 64 (4 * 51) +
    BitVec.ofNat 64 (4 * 7))
  panic : PanicOK L panicA
  exit : ExitOK L exitA
  disj : LayoutDisjoint L
  noexit : ∀ k, k < 59 → S + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr

theorem excTail_at {panicF : BitVec 19} {exitF : BitVec 26} {S : BitVec 64} {s : ArmState}
    (h : AsmAt s S (slowStub panicF exitF)) :
    AsmAt s (S + BitVec.ofNat 64 (4 * 51)) (excTail panicF exitF) := by
  refine AsmAt.pick h 51 (by rw [slowStub_length]; rfl) fun i hi => ?_
  simp only [excTail, List.length_cons, List.length_nil] at hi
  interval_cases i <;> rfl

/-- From word 51 with X17 = q: the exits. -/
theorem exc_path {L : Layout} {S : BitVec 64} {panicF : BitVec 19} {exitF : BitVec 26}
    {panicA exitA : BitVec 64} (F : StubFacts L S panicF exitF panicA exitA) {s : ArmState} (hpc : read_pc s = S + BitVec.ofNat 64 (4 * 51))
    {q i : Nat} (hq : q < 2 ^ 32) (h17 : read_gpr 64 (X 17) s = BitVec.ofNat 64 q)
    (h14 : read_gpr 64 (X 14) s = BitVec.ofNat 64 i)
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory} (hfix : Fixed target L s)
    (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec) :
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s) (excExit i gas φ μ (excOf q)) :=
  exc_block panicF exitF F.hP F.hE F.panic F.exit
    (fun k hk => by rw [add4]; exact F.noexit _ (by omega)) hpc hfix.2.2.2.2.2.2.2
    (excTail_at (F.code s hfix)) hq h17 h14 hfix hregs hmem hgas

theorem stub_pick {panicF : BitVec 19} {exitF : BitVec 26} {S : BitVec 64} {s : ArmState}
    (h : AsmAt s S (slowStub panicF exitF)) (k : Nat) (ys : List ArmInst)
    (hk : k + ys.length ≤ 59)
    (hy : ∀ i (hi : i < ys.length), (slowStub panicF exitF)[k + i]'(by rw [slowStub_length]; omega) = ys[i]) :
    AsmAt s (S + BitVec.ofNat 64 (4 * k)) ys :=
  AsmAt.pick h k (by rw [slowStub_length]; exact hk) hy

/-- `bad1` (word 50): X17 := a, then the exits. -/
theorem bad1_path {L : Layout} {S : BitVec 64} {panicF : BitVec 19} {exitF : BitVec 26}
    {panicA exitA : BitVec 64} (F : StubFacts L S panicF exitF panicA exitA) {s : ArmState}
    (hpc : read_pc s = S + BitVec.ofNat 64 (4 * 50)) {a i : Nat} (ha : a < 2 ^ 32)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) (h14 : read_gpr 64 (X 14) s = BitVec.ofNat 64 i)
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory} (hfix : Fixed target L s)
    (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec) :
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s) (excExit i gas φ μ (excOf a)) := by
  have herr := hfix.2.2.2.2.2.2.2
  have hasm := stub_pick (F.code s hfix) 50 [lsrImm (X 17) (X 13) 0#6] (by decide)
    (fun i hi => by simp at hi; subst hi; rfl)
  have hw := regWrite_regStep s (X 17) (read_gpr 64 (X 13) s >>> (0#6 : BitVec 6).toNat)
  rw [← exec_lsrImm _ _ _ _ (by decide) (by decide)] at hw
  obtain ⟨T1, G1, O1⟩ := (STrack.start hpc).scratch hasm (by simp) herr (r := X 17) (by decide)
    (by simpa using hw)
  obtain ⟨fix1, regs1, mem1, gas1⟩ := keepS_inv T1.frame T1.keep hfix hregs hmem hgas
  obtain ⟨m, hm0, segm, hatm⟩ := exc_path F (by rw [T1.pc, add4]) ha (by rw [G1, h13]; try simp)
    (by rw [O1 _ (by decide), h14]) fix1 regs1 mem1 gas1
  refine ⟨1 + m, by omega, ?_, by rw [Isa.run_add]; exact T1.run ▸ hatm⟩
  refine (seg_straight T1.straight fun k hk => ?_).trans (T1.run ▸ segm)
  rw [add4]; exact F.noexit _ (by omega)

/-- `bad2` (words 47–49): X17 := (a + n − 1) mod 2^32, then the exits. -/
theorem bad2_path {L : Layout} {S : BitVec 64} {panicF : BitVec 19} {exitF : BitVec 26}
    {panicA exitA : BitVec 64} (F : StubFacts L S panicF exitF panicA exitA) {s : ArmState}
    (hpc : read_pc s = S + BitVec.ofNat 64 (4 * 47)) {a n i : Nat} (ha : a < 2 ^ 32) (hn0 : 1 ≤ n)
    (hn : n ≤ 8)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) (h16 : read_gpr 64 (X 16) s = BitVec.ofNat 64 n)
    (h14 : read_gpr 64 (X 14) s = BitVec.ofNat 64 i)
    {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory} (hfix : Fixed target L s)
    (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec) :
    ∃ m, 0 < m ∧ Segment target L s m ∧
      AtExit target L (target.isa.run m s) (excExit i gas φ μ (excOf ((a + n - 1) % 2 ^ 32))) := by
  have herr := hfix.2.2.2.2.2.2.2
  have hasm := stub_pick (F.code s hfix) 47 [addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12,
    bImm (off26 49 51)] (by decide) (fun i hi => by
      simp at hi; interval_cases i <;> rfl)
  obtain ⟨T1, G1, O1⟩ := (STrack.start hpc).scratch hasm (by simp) herr (r := X 17) (by decide)
    (by simpa using (exec_addRegW s (X 17) (X 13) (X 16) (by decide) (by decide) (by decide) ▸
      regWrite_regStep s _ _))
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm (by simp) herr (r := X 17) (by decide)
    (by simpa using (exec_subImmW (stepi s) (X 17) (X 17) 1#12 (by decide) ▸
      regWrite_regStep (stepi s) _ _))
  have v17 : read_gpr 64 (X 17) (stepi (stepi s)) = BitVec.ofNat 64 ((a + n - 1) % 2 ^ 32) := by
    rw [G2, read_gpr32, G1, read_gpr32, read_gpr32, h13, h16]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega
  have hx3 : exec_inst [addRegW (X 17) (X 13) (X 16), subImmW (X 17) (X 17) 1#12,
      bImm (off26 49 51)][2] (stepi (stepi s)) =
      write_pc (S + BitVec.ofNat 64 (4 * 51)) (stepi (stepi s)) := by
    show exec_inst (bImm (off26 49 51)) _ = _
    rw [exec_bImm, T2.pc]
    simp only [BitVec.add_assoc]
    congr 2
  obtain ⟨S3, P3, G3, K3⟩ := T2.jump hasm (by simp) herr hx3
  obtain ⟨fix3, regs3, mem3, gas3⟩ := keepS_inv S3.frame K3 hfix hregs hmem hgas
  obtain ⟨m, hm0, segm, hatm⟩ := exc_path F P3 (Nat.mod_lt _ (by decide)) (by rw [G3, v17])
    (by rw [G3, O2 _ (by decide), O1 _ (by decide), h14]) fix3 regs3 mem3 gas3
  refine ⟨3 + m, by omega, ?_, by rw [Isa.run_add]; exact S3.1 ▸ hatm⟩
  refine (seg_straight S3 fun k hk => ?_).trans (S3.1 ▸ segm)
  rw [add4]; exact F.noexit _ (by omega)

/-! ## The loads' common part (words 16–30) -/

theorem off19_18_50 : BitVec.signExtend 64 (off19 18 50 ++ 0b00#2) = BitVec.ofNat 64 (4 * 32) := by decide
theorem off19_23_47 : BitVec.signExtend 64 (off19 23 47 ++ 0b00#2) = BitVec.ofNat 64 (4 * 24) := by decide
theorem off19_34_50 : BitVec.signExtend 64 (off19 34 50 ++ 0b00#2) = BitVec.ofNat 64 (4 * 16) := by decide
theorem off19_40_47 : BitVec.signExtend 64 (off19 40 47 ++ 0b00#2) = BitVec.ofNat 64 (4 * 7) := by decide

/-- What the slow path promises on success, for the state `s'` reached from `s`. -/
def SlowDone (L : Layout) (w : Bool) (n a : Nat) (φ : PVM.Regs) (μ : PVM.Memory) (v ret : BitVec 64)
    (s s' : ArmState) : Prop :=
  read_pc s' = ret ∧ Fixed target L s' ∧ (∀ x, fetch_inst x s' = fetch_inst x s) ∧
    RegsRel target s' φ ∧
    (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → read_gpr 64 r s' = read_gpr 64 r s) ∧
    (if w then MemRel target L s' (μ.writeN a (PVM.Num.encodeLE n v.toNat))
     else MemRel target L s' μ ∧
       read_gpr 64 (X 15) s' = BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN a n)))

/-- The (shared) shape of both common parts' result. -/
def CommonOK (L : Layout) (w : Bool) (n a i : Nat) (gas : UInt64) (φ : PVM.Regs)
    (μ : PVM.Memory) (v ret : BitVec 64) (s : ArmState) : Prop :=
  ∃ m, 0 < m ∧ Segment target L s m ∧
    match accessExc μ w a n with
    | none => SlowDone L w n a φ μ v ret s (target.isa.run m s)
    | some e => AtExit target L (target.isa.run m s) (excExit i gas φ μ e)

theorem retStep {s : ArmState} {a : BitVec 64} (hasm : AsmAt s a [retReg linkReg]) (hpc : read_pc s = a)
    (herr : read_err s = StateError.None) :
    stepi s = write_pc (read_gpr 64 linkReg s) s := by
  rw [step_asm hasm hpc herr, exec_retReg]

/-- X17 := (a + n − 1) mod 2^32 (two steps), from a tracked state. -/
theorem lastAddr_steps {s₀ s : ArmState} {here : BitVec 64} {m : Nat} {xs : List ArmInst}
    (T : STrack s₀ here m s) (hasm : AsmAt s₀ here xs) (hm : m + 1 < xs.length)
    (herr : read_err s₀ = StateError.None)
    (h0 : xs[m] = addRegW (X 17) (X 13) (X 16)) (h1 : xs[m + 1] = subImmW (X 17) (X 17) 1#12)
    {a n : Nat} (hn0 : 1 ≤ n) (hn : n ≤ 8) (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a)
    (h16 : read_gpr 64 (X 16) s = BitVec.ofNat 64 n) :
    STrack s₀ here (m + 2) (stepi (stepi s)) ∧
      read_gpr 64 (X 17) (stepi (stepi s)) = BitVec.ofNat 64 ((a + n - 1) % 2 ^ 32) ∧
      ∀ r, r ≠ X 17 → read_gpr 64 r (stepi (stepi s)) = read_gpr 64 r s := by
  obtain ⟨T1, G1, O1⟩ := T.scratch hasm (by omega) herr (r := X 17) (by decide)
    (by rw [h0]; exact exec_addRegW s (X 17) (X 13) (X 16) (by decide) (by decide) (by decide) ▸
      regWrite_regStep s _ _)
  obtain ⟨T2, G2, O2⟩ := T1.scratch hasm hm herr (r := X 17) (by decide)
    (by rw [h1]; exact exec_subImmW (stepi s) (X 17) (X 17) 1#12 (by decide) ▸
      regWrite_regStep (stepi s) _ _)
  refine ⟨T2, ?_, fun r hr => (O2 r hr).trans (O1 r hr)⟩
  rw [G2, read_gpr32, G1, read_gpr32, read_gpr32, h13, h16]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega

theorem common_r_ok {L : Layout} {S : BitVec 64} {panicF : BitVec 19} {exitF : BitVec 26}
    {panicA exitA : BitVec 64} (F : StubFacts L S panicF exitF panicA exitA) {s : ArmState}
    (hpc : read_pc s = S + BitVec.ofNat 64 (4 * 16)) {n a i : Nat} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} {ret : BitVec 64} (hn0 : 1 ≤ n) (hn : n ≤ 8) (ha : a < 2 ^ 32)
    (hfix : Fixed target L s) (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) (h14 : read_gpr 64 (X 14) s = BitVec.ofNat 64 i)
    (h16 : read_gpr 64 (X 16) s = BitVec.ofNat 64 n) (h30 : read_gpr 64 linkReg s = ret) :
    CommonOK L false n a i gas φ μ 0 ret s := by
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2.2
  have code := F.code s hfix
  -- first page check
  have hasm1 := stub_pick code 16 (chkCode false (X 13) (off19 18 50)) (by decide)
    (fun j hj => by simp [chkCode] at hj; interval_cases j <;> rfl)
  obtain ⟨S1, K1, O1, P1⟩ := chk_block false (src := X 13) (by decide) (off19 18 50) hpc herr hasm1
    hfix hmem ha h13
  have hl1 : (chkCode false (X 13) (off19 18 50)).length = 3 := rfl
  rw [hl1] at S1 K1 O1 P1
  set s1 := target.isa.run 3 s
  obtain ⟨fix1, regs1, mem1, gas1⟩ := keepS_inv S1.frame K1 hfix hregs hmem hgas
  have seg1 : Segment target L s 3 := seg_straight S1 fun k hk => by
    rw [add4]; exact F.noexit _ (by omega)
  unfold CommonOK
  rw [accessExc_stub μ false a n ha (by omega) (by omega)]
  by_cases hA : Spec.Pvm.accessible μ false a = true
  · rw [if_pos hA, add4] at P1
    rw [if_neg (by simp [hA])]
    -- X17 := (a + n − 1) mod 2^32
    have hasm2 := stub_pick (F.code s1 fix1) 19 [addRegW (X 17) (X 13) (X 16),
      subImmW (X 17) (X 17) 1#12] (by decide) (fun j hj => by simp at hj; interval_cases j <;> rfl)
    obtain ⟨T2, G2, O2⟩ := lastAddr_steps (STrack.start P1) hasm2 (by simp) fix1.2.2.2.2.2.2.2 rfl rfl
      hn0 hn (by rw [O1 _ (by decide), h13]) (by rw [O1 _ (by decide), h16])
    set s2 := stepi (stepi s1)
    obtain ⟨fix2, regs2, mem2, gas2⟩ := keepS_inv T2.frame T2.keep fix1 regs1 mem1 gas1
    have err2 : read_err s2 = StateError.None := fix2.2.2.2.2.2.2.2
    -- second page check
    have hasm3 := stub_pick (F.code s2 fix2) 21 (chkCode false (X 17) (off19 23 47)) (by decide)
      (fun j hj => by simp [chkCode] at hj; interval_cases j <;> rfl)
    have hpc2 : read_pc s2 = S + BitVec.ofNat 64 (4 * 21) := by rw [T2.pc, add4]
    obtain ⟨S3, K3, O3, P3⟩ := chk_block false (src := X 17) (by decide) (off19 23 47) hpc2 err2
      hasm3 fix2 mem2 (Nat.mod_lt _ (by decide)) G2
    have hl3 : (chkCode false (X 17) (off19 23 47)).length = 3 := rfl
    rw [hl3] at S3 K3 O3 P3
    set s3 := target.isa.run 3 s2
    obtain ⟨fix3, regs3, mem3, gas3⟩ := keepS_inv S3.frame K3 fix2 regs2 mem2 gas2
    have seg2 : Segment target L s1 (2 + 3) := by
      refine (seg_straight T2.straight fun k hk => ?_).trans (T2.run ▸ seg_straight S3 fun k hk => ?_)
      · rw [add4]; exact F.noexit _ (by omega)
      · rw [add4]; exact F.noexit _ (by omega)
    have run23 : target.isa.run (2 + 3) s1 = s3 := by rw [Isa.run_add]; rfl
    have x13_3 : read_gpr 64 (X 13) s3 = BitVec.ofNat 64 a := by
      rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h13]
    have x16_3 : read_gpr 64 (X 16) s3 = BitVec.ofNat 64 n := by
      rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h16]
    have x14_3 : read_gpr 64 (X 14) s3 = BitVec.ofNat 64 i := by
      rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h14]
    by_cases hB : Spec.Pvm.accessible μ false ((a + n - 1) % 2 ^ 32) = true
    · rw [if_pos hB, add4] at P3
      rw [if_neg (by rw [hB]; decide)]
      have err3 := fix3.2.2.2.2.2.2.2
      -- MOVZ X15, #0
      have hasm4 := stub_pick (F.code s3 fix3) 24 [movz (X 15) 0 0#16] (by decide)
        (fun j hj => by simp at hj; subst hj; rfl)
      obtain ⟨T4, G4, O4⟩ := (STrack.start P3).scratch hasm4 (by simp) err3 (r := X 15) (by decide)
        (by simpa using regWrite_movz s3 (r := X 15) (by decide) 0 0#16)
      set s4 := stepi s3
      obtain ⟨fix4, regs4, mem4, gas4⟩ := keepS_inv T4.frame T4.keep fix3 regs3 mem3 gas3
      -- the loop
      have hasmL := stub_pick (F.code s4 fix4) 25 loadLoop (by decide)
        (fun j hj => by simp [loadLoop] at hj; interval_cases j <;> rfl)
      obtain ⟨segL, FL, KL, PL, AL, VL⟩ := load_loop (L := L) (μ := μ) hn ha
        (fun k hk => by rw [add4]; exact F.noexit _ (by omega)) n hn0 (le_refl n) s4
        (by rw [T4.pc, add4]) fix4.2.2.2.2.2.2.2 hasmL fix4 mem4
        (by rw [O4 _ (by decide), x16_3]) (by rw [O4 _ (by decide), x13_3])
        (by rw [G4]; simp [Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil])
      set sL := target.isa.run (5 * n) s4
      have fixL : Fixed target L sL := fixed_frame FL (fun q h1 _ => KL q (.inr (by omega))) fix4
      -- RET
      have hasmR := stub_pick (F.code sL fixL) 30 [retReg linkReg] (by decide)
        (fun j hj => by simp at hj; subst hj; rfl)
      have hsR := retStep hasmR (by rw [PL, add4]) fixL.2.2.2.2.2.2.2
      have hFR : Frame sL (stepi sL) := hsR ▸ Frame.write_pc _ _
      have hgR : ∀ q, read_gpr 64 q (stepi sL) = read_gpr 64 q sL := fun q => by
        rw [hsR, read_gpr_write_pc]
      have keepAll : KeepS s (stepi sL) := fun q hq => by
        rw [hgR, KL q hq, T4.keep q hq, K3 q hq, T2.keep q hq, K1 q hq]
      have frameAll : Frame s (stepi sL) :=
        S1.frame.trans (T2.frame.trans (S3.frame.trans (T4.frame.trans (FL.trans hFR))))
      refine ⟨3 + (2 + 3) + 1 + 5 * n + 1, by omega, ?_, ?_⟩
      · refine (((seg1.trans seg2).trans ?_).trans ?_).trans ?_
        · rw [Isa.run_add, run23]
          exact seg_straight T4.straight fun k hk => by rw [add4]; exact F.noexit _ (by omega)
        · rw [Isa.run_add, Isa.run_add, run23, T4.run]; exact segL
        · rw [Isa.run_add, Isa.run_add, Isa.run_add, run23, T4.run]
          exact seg_one (by rw [PL, add4]; exact F.noexit _ (by omega))
            (fun x _ => by rw [hsR]; exact (Frame.write_pc _ _).2.1 x)
      · have hrun : target.isa.run (3 + (2 + 3) + 1 + 5 * n + 1) s = stepi sL := by
          rw [Isa.run_add, Isa.run_add, Isa.run_add, Isa.run_add, run23, T4.run]; rfl
        rw [hrun]
        refine ⟨by rw [hsR, read_pc_write_pc, ← hgR, keepAll linkReg (by decide)]; exact h30,
          fixed_frame frameAll (fun q h1 _ => keepAll q (.inr (by omega))) hfix,
          fun x => frameAll.1 x, fun k => (keepAll _ (.inl (regMap_lt k))).trans (hregs k),
          fun r h1 _ => keepAll r (.inr (by omega)), ?_⟩
        simp only [Bool.false_eq_true, if_false]
        exact ⟨memRel_frame frameAll hmem, by rw [hgR, VL]⟩
    · -- the second page is bad: bad2
      rw [if_neg hB] at P3
      rw [if_pos (by simpa using hB)]
      obtain ⟨m, hm0, segm, hatm⟩ := bad2_path F (by rw [P3, off19_23_47, add4, add4]) ha hn0 hn
        x13_3 x16_3 x14_3 fix3 regs3 mem3 gas3
      refine ⟨3 + (2 + 3) + m, by omega, ?_, ?_⟩
      · refine (seg1.trans seg2).trans ?_
        rw [Isa.run_add, run23]; exact segm
      · rw [Isa.run_add, Isa.run_add, run23]; exact hatm
  · -- the first page is bad: bad1
    rw [if_neg hA] at P1
    rw [if_pos (by simpa using hA)]
    obtain ⟨m, hm0, segm, hatm⟩ := bad1_path F (by rw [P1, off19_18_50, add4, add4]) ha
      (by rw [O1 _ (by decide), h13]) (by rw [O1 _ (by decide), h14]) fix1 regs1 mem1 gas1
    exact ⟨3 + m, by omega, seg1.trans segm, by rw [Isa.run_add]; exact hatm⟩

theorem common_w_ok {L : Layout} {S : BitVec 64} {panicF : BitVec 19} {exitF : BitVec 26}
    {panicA exitA : BitVec 64} (F : StubFacts L S panicF exitF panicA exitA) {s : ArmState}
    (hpc : read_pc s = S + BitVec.ofNat 64 (4 * 31)) {n a i : Nat} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} {ret : BitVec 64} (hn0 : 1 ≤ n) (hn : n ≤ 8) (ha : a < 2 ^ 32)
    (hfix : Fixed target L s) (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) (h14 : read_gpr 64 (X 14) s = BitVec.ofNat 64 i)
    (h16 : read_gpr 64 (X 16) s = BitVec.ofNat 64 n) (h30 : read_gpr 64 linkReg s = ret)
    {v : BitVec 64} (h15 : read_gpr 64 (X 15) s = v) :
    CommonOK L true n a i gas φ μ v ret s := by
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2.2
  have code := F.code s hfix
  -- first page check
  have hasm1 := stub_pick code 31 (chkCode true (X 13) (off19 34 50)) (by decide)
    (fun j hj => by simp [chkCode] at hj; interval_cases j <;> rfl)
  obtain ⟨S1, K1, O1, P1⟩ := chk_block true (src := X 13) (by decide) (off19 34 50) hpc herr hasm1
    hfix hmem ha h13
  have hl1 : (chkCode true (X 13) (off19 34 50)).length = 4 := rfl
  rw [hl1] at S1 K1 O1 P1
  set s1 := target.isa.run 4 s
  obtain ⟨fix1, regs1, mem1, gas1⟩ := keepS_inv S1.frame K1 hfix hregs hmem hgas
  have seg1 : Segment target L s 4 := seg_straight S1 fun k hk => by
    rw [add4]; exact F.noexit _ (by omega)
  unfold CommonOK
  rw [accessExc_stub μ true a n ha (by omega) (by omega)]
  by_cases hA : Spec.Pvm.accessible μ true a = true
  · rw [if_pos hA, add4] at P1
    rw [if_neg (by simp [hA])]
    -- X17 := (a + n − 1) mod 2^32
    have hasm2 := stub_pick (F.code s1 fix1) 35 [addRegW (X 17) (X 13) (X 16),
      subImmW (X 17) (X 17) 1#12] (by decide) (fun j hj => by simp at hj; interval_cases j <;> rfl)
    obtain ⟨T2, G2, O2⟩ := lastAddr_steps (STrack.start P1) hasm2 (by simp) fix1.2.2.2.2.2.2.2 rfl rfl
      hn0 hn (by rw [O1 _ (by decide), h13]) (by rw [O1 _ (by decide), h16])
    set s2 := stepi (stepi s1)
    obtain ⟨fix2, regs2, mem2, gas2⟩ := keepS_inv T2.frame T2.keep fix1 regs1 mem1 gas1
    have err2 : read_err s2 = StateError.None := fix2.2.2.2.2.2.2.2
    -- second page check
    have hasm3 := stub_pick (F.code s2 fix2) 37 (chkCode true (X 17) (off19 40 47)) (by decide)
      (fun j hj => by simp [chkCode] at hj; interval_cases j <;> rfl)
    have hpc2 : read_pc s2 = S + BitVec.ofNat 64 (4 * 37) := by rw [T2.pc, add4]
    obtain ⟨S3, K3, O3, P3⟩ := chk_block true (src := X 17) (by decide) (off19 40 47) hpc2 err2
      hasm3 fix2 mem2 (Nat.mod_lt _ (by decide)) G2
    have hl3 : (chkCode true (X 17) (off19 40 47)).length = 4 := rfl
    rw [hl3] at S3 K3 O3 P3
    set s3 := target.isa.run 4 s2
    obtain ⟨fix3, regs3, mem3, gas3⟩ := keepS_inv S3.frame K3 fix2 regs2 mem2 gas2
    have seg2 : Segment target L s1 (2 + 4) := by
      refine (seg_straight T2.straight fun k hk => ?_).trans (T2.run ▸ seg_straight S3 fun k hk => ?_)
      · rw [add4]; exact F.noexit _ (by omega)
      · rw [add4]; exact F.noexit _ (by omega)
    have run23 : target.isa.run (2 + 4) s1 = s3 := by rw [Isa.run_add]; rfl
    have x13_3 : read_gpr 64 (X 13) s3 = BitVec.ofNat 64 a := by
      rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h13]
    have x16_3 : read_gpr 64 (X 16) s3 = BitVec.ofNat 64 n := by
      rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h16]
    have x14_3 : read_gpr 64 (X 14) s3 = BitVec.ofNat 64 i := by
      rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h14]
    by_cases hB : Spec.Pvm.accessible μ true ((a + n - 1) % 2 ^ 32) = true
    · rw [if_pos hB, add4] at P3
      rw [if_neg (by rw [hB]; decide)]
      have err3 := fix3.2.2.2.2.2.2.2
      -- the loop
      have hasmL := stub_pick (F.code s3 fix3) 41 storeLoop (by decide)
        (fun j hj => by simp [storeLoop] at hj; interval_cases j <;> rfl)
      obtain ⟨segL, FL, KL, fixL, errL, PL, ML⟩ := store_loop (L := L) (μ := μ) F.disj hn ha v
        (fun k hk => by rw [add4]; exact F.noexit _ (by omega)) n hn0 (le_refl n) s3
        P3 err3 hasmL fix3 x16_3 (by rw [x13_3, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt ha])
        (by rw [O3 _ (by decide), O2 _ (by decide), O1 _ (by decide), h15]; simp)
        (by simpa [Spec.Pvm.encodeLE_zero, Spec.Pvm.writeN_nil] using mem3)
      set sL := target.isa.run (5 * n) s3
      -- RET
      have hasmR := stub_pick (F.code sL fixL) 46 [retReg linkReg] (by decide)
        (fun j hj => by simp at hj; subst hj; rfl)
      have hsR := retStep hasmR (by rw [PL, add4]) errL
      have hgR : ∀ q, read_gpr 64 q (stepi sL) = read_gpr 64 q sL := fun q => by
        rw [hsR, read_gpr_write_pc]
      have keepAll : KeepS s (stepi sL) := fun q hq => by
        rw [hgR, KL q hq, K3 q hq, T2.keep q hq, K1 q hq]
      have frame3 : Frame s s3 := S1.frame.trans (T2.frame.trans S3.frame)
      have fetchAll : ∀ x, fetch_inst x (stepi sL) = fetch_inst x s := fun x => by
        rw [hsR]; simp only [write_pc, fetch_inst_of_w]; rw [FL x]; exact frame3.1 x
      refine ⟨4 + (2 + 4) + 5 * n + 1, by omega, ?_, ?_⟩
      · refine ((seg1.trans seg2).trans ?_).trans ?_
        · rw [Isa.run_add, run23]; exact segL
        · rw [Isa.run_add, Isa.run_add, run23]
          exact seg_one (by rw [PL, add4]; exact F.noexit _ (by omega))
            (fun x _ => by rw [hsR]; exact (Frame.write_pc _ _).2.1 x)
      · have hrun : target.isa.run (4 + (2 + 4) + 5 * n + 1) s = stepi sL := by
          rw [Isa.run_add, Isa.run_add, Isa.run_add, run23]; rfl
        rw [hrun]
        refine ⟨by rw [hsR, read_pc_write_pc, ← hgR, keepAll linkReg (by decide)]; exact h30,
          by rw [hsR]; exact fixed_frame (Frame.write_pc _ _) (fun q _ _ => read_gpr_write_pc _ _ _) fixL,
          fetchAll, fun k => (keepAll _ (.inl (regMap_lt k))).trans (hregs k),
          fun r h1 _ => keepAll r (.inr (by omega)), ?_⟩
        simp only [if_true]
        rw [hsR]; exact memRel_frame (Frame.write_pc _ _) ML
    · -- the second page is bad: bad2
      rw [if_neg hB] at P3
      rw [if_pos (by simpa using hB)]
      obtain ⟨m, hm0, segm, hatm⟩ := bad2_path F (by rw [P3, off19_40_47, add4, add4]) ha hn0 hn
        x13_3 x16_3 x14_3 fix3 regs3 mem3 gas3
      refine ⟨4 + (2 + 4) + m, by omega, ?_, ?_⟩
      · refine (seg1.trans seg2).trans ?_
        rw [Isa.run_add, run23]; exact segm
      · rw [Isa.run_add, Isa.run_add, run23]; exact hatm
  · -- the first page is bad: bad1
    rw [if_neg hA] at P1
    rw [if_pos (by simpa using hA)]
    obtain ⟨m, hm0, segm, hatm⟩ := bad1_path F (by rw [P1, off19_34_50, add4, add4]) ha
      (by rw [O1 _ (by decide), h13]) (by rw [O1 _ (by decide), h14]) fix1 regs1 mem1 gas1
    exact ⟨4 + m, by omega, seg1.trans segm, by rw [Isa.run_add]; exact hatm⟩

/-! ## The slow path's contract -/

theorem slowIndex_lt (n : Nat) (w : Bool) : slowIndex n w < 8 := by
  unfold slowIndex; split <;> cases w <;> simp

/-- **The slow-path stub meets `SlowPathOK`**, given its code at `S`, the panic and exit stubs'
    contracts (`PanicOK`, `ExitOK`, agreed with 2c), the branch fields to them, `LayoutDisjoint` and
    that none of its addresses is the return address. -/
theorem slowPathOK_holds {L : Layout} {S : BitVec 64} {panicF : BitVec 19} {exitF : BitVec 26}
    {panicA exitA : BitVec 64} (F : StubFacts L S panicF exitF panicA exitA) :
    SlowPathOK L (slowEntryAt S) := by
  intro n w hn s a i gas φ μ v ret ha _hi hpc hfix hregs hmem hgas h13 h14 h15 h30
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2.2
  have hn' : 1 ≤ n ∧ n ≤ 8 := by rcases hn with h | h | h | h <;> omega
  obtain ⟨S2, P2, X2, O2⟩ := entry_block n w hn panicF exitF (F.code s hfix) hpc herr
  set s2 := target.isa.run 2 s
  have K2 : KeepS s s2 := fun q hq => O2 q (fun e => by subst e; simp at hq)
  obtain ⟨fix2, regs2, mem2, gas2⟩ := keepS_inv S2.frame K2 hfix hregs hmem hgas
  have seg2 : Segment target L s 2 := seg_straight S2 fun k hk => by
    simp only [slowEntryAt]; rw [show 8 * slowIndex n w = 4 * (2 * slowIndex n w) by ring, add4]
    exact F.noexit _ (by have := slowIndex_lt n w; omega)
  have x13 : read_gpr 64 (X 13) s2 = BitVec.ofNat 64 a := by rw [O2 _ (by decide), h13]
  have x14 : read_gpr 64 (X 14) s2 = BitVec.ofNat 64 i := by rw [O2 _ (by decide), h14]
  have x30 : read_gpr 64 linkReg s2 = ret := by rw [O2 _ (by decide), h30]
  -- the common part, then back to `s`
  have lift : CommonOK L w n a i gas φ μ v ret s2 →
      ∃ m, 0 < m ∧ Segment target L s m ∧
        match accessExc μ w a n with
        | none =>
          read_pc (target.isa.run m s) = ret ∧ Fixed target L (target.isa.run m s) ∧
          (∀ x, fetch_inst x (target.isa.run m s) = fetch_inst x s) ∧
          RegsRel target (target.isa.run m s) φ ∧
          (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
            read_gpr 64 r (target.isa.run m s) = read_gpr 64 r s) ∧
          (if w then
            MemRel target L (target.isa.run m s) (μ.writeN a (PVM.Num.encodeLE n v.toNat))
          else
            MemRel target L (target.isa.run m s) μ ∧
            read_gpr 64 (X 15) (target.isa.run m s) =
              BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN a n)))
        | some e => AtExit target L (target.isa.run m s) (excExit i gas φ μ e) := by
    intro ⟨m, hm0, segm, res⟩
    refine ⟨2 + m, by omega, seg2.trans segm, ?_⟩
    rw [Isa.run_add]
    revert res
    rcases accessExc μ w a n with _ | e
    · intro ⟨p, fx, fe, rg, hi19, mr⟩
      exact ⟨p, fx, fun x => (fe x).trans (S2.frame.1 x), rg,
        fun r h1 h2 => (hi19 r h1 h2).trans (K2 r (.inr (by omega))), mr⟩
    · exact id
  cases w
  · exact lift (common_r_ok F (by rw [P2]; rfl) hn'.1 hn'.2 ha fix2 regs2 mem2 gas2 x13 x14 X2 x30)
  · exact lift (common_w_ok F (by rw [P2]; rfl) hn'.1 hn'.2 ha fix2 regs2 mem2 gas2 x13 x14 X2 x30
      (by rw [O2 _ (by decide)]; exact h15 rfl))

end Recomp.Arm64.Mem
