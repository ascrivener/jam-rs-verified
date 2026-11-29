import RecompArm64.Templates.MemFast
import Recomp.Core.Simulation

/-!
# The memory template's proof (group 2b), part 2: `MemTemplateOK`

The blocks of `MemFast` composed along the template's two paths: the fast path (one page,
permission allows) and the slow path (the call to the shared stub, by `SlowPathOK`).
-/

namespace Recomp.Arm64.Mem

open RecompilerCore Spec.Recomp

/-! ## Positions -/

theorem AsmAt.sub {s : ArmState} {a : BitVec 64} {pre ys post xs : List ArmInst}
    (h : AsmAt s a xs) (hx : xs = pre ++ ys ++ post) :
    AsmAt s (a + BitVec.ofNat 64 (4 * pre.length)) ys := by
  subst hx; exact h.append_left.append_right

theorem checkCode_length (acc : Acc) (δ : Nat) :
    (checkCode acc δ).length = (checkCode acc 0).length := by
  unfold checkCode; split <;> rfl

theorem permCode_length (acc : Acc) (δ : Nat) :
    (permCode acc δ).length = (permCode acc 0).length := by
  unfold permCode; split <;> rfl

theorem callCode_length (near : Bool) (x y : BitVec 64) :
    (callCode near x y).length = (callCode near 0 0).length := by
  cases near <;> simp [callCode, farJump]

theorem add4_one (a : BitVec 64) (j : Nat) :
    a + BitVec.ofNat 64 (4 * j) + 4#64 = a + BitVec.ofNat 64 (4 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem add4 (a : BitVec 64) (j k : Nat) :
    a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (j + k)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## Segments of straight runs -/

theorem seg_straight {L : Layout} {s s' : ArmState} {a : BitVec 64} {m : Nat}
    (h : Straight s a m s') (hex : ∀ k, k < m → a + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr) :
    Segment target L s m := by
  refine ⟨fun k hk => ?_, fun k hk x _ => ?_⟩
  · show read_pc _ ≠ _
    rw [(h.2 k (Nat.le_of_lt hk)).2 hk]; exact hex k hk
  · exact (h.2 k hk).1.2.1 x

/-- One step that stays off the exit and writes only the writable area. -/
theorem seg_one {L : Layout} {s : ArmState} (hpc : read_pc s ≠ L.exitAddr)
    (hconf : ∀ x, ¬ L.Writable x → read_mem x (stepi s) = read_mem x s) :
    Segment target L s 1 := by
  refine ⟨fun k hk => ?_, fun k hk x hx => ?_⟩
  · obtain rfl : k = 0 := by omega
    exact hpc
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rfl
    · exact hconf x hx

/-! ## The post-condition, by ε^μ -/

/-- Where the template must end: by jam-lean's ε^μ of the access, at the next instruction's
    no-charge entry with the access done, or at the exit. -/
def MemPost (L : Layout) (P : PVM.Program) (i : Nat) (gas : UInt64) (φ : PVM.Regs)
    (μ : PVM.Memory) (acc : Acc) (s' : ArmState) : Prop :=
  match accessExc μ acc.w (acc.addr φ) acc.n with
  | none => AtPvm target L s' (P.next i) gas true (acc.post φ μ).1 (acc.post φ μ).2
  | some e => AtExit target L s' (excExit i gas φ μ e)

theorem instrPost_of_memPost {L : Layout} {P : PVM.Program} {i : Nat} {gas : UInt64}
    {φ : PVM.Regs} {μ : PVM.Memory} {ins : PVM.Instr} {acc : Acc} (hd : P.decode i = some ins)
    (hacc : accOf ins = some acc) {s' : ArmState} (h : MemPost L P i gas φ μ acc s') :
    InstrPost target L P i gas φ μ s' := by
  have hm : Spec.Pvm.isMemRow ins = true := by rw [← accOf_isSome, hacc]; rfl
  have hT := isTerminator_of_memRow P i hd hm
  unfold InstrPost
  rw [freeStep_of_accOf hd hacc]
  unfold MemPost at h
  rcases he : accessExc μ acc.w (acc.addr φ) acc.n with _ | _ | p <;> rw [he] at h <;>
    simp only [hT, Bool.not_false, Bool.false_and, Bool.not_false] <;> exact h

/-! ## The slow tail -/

/-- The slow part of the template (from the slow label on). -/
def slowCode (near : Bool) (E : Nat → Bool → BitVec 64) (base : BitVec 64) (i : Nat)
    (acc : Acc) : List ArmInst :=
  [movz (X 14) 0 (chunk (BitVec.ofNat 64 i) 0), movk (X 14) 1 (chunk (BitVec.ofNat 64 i) 1)] ++
  argCode acc ++ callCode near (callAt base acc) (E acc.n acc.w) ++ fixCode acc

theorem slowCode_length (near : Bool) (E : Nat → Bool → BitVec 64) (base : BitVec 64) (i : Nat)
    (acc : Acc) : (slowCode near E base i acc).length = slowLen near acc := by
  simp [slowCode, slowLen, callCode_length near (callAt base acc)]; omega

/-- The value a store writes, as the slow path receives it in X15. -/
def storeVal (acc : Acc) (φ : PVM.Regs) : BitVec 64 :=
  match acc.kind with
  | .storeReg a => (φ.get a).toBitVec
  | .storeImm v => v.toBitVec
  | .load _ _ => 0

theorem AsmAt.of_fetch {s s' : ArmState} (h : ∀ x, fetch_inst x s' = fetch_inst x s)
    {a : BitVec 64} {xs : List ArmInst} (hc : AsmAt s a xs) : AsmAt s' a xs := by
  intro k hk
  obtain ⟨w, hw, hd⟩ := hc k hk
  exact ⟨w, (h _).trans hw, hd⟩

theorem fixed_keep {L : Layout} {s s' : ArmState} (hF : Frame s s')
    (hk : ∀ r : BitVec 5, 20 ≤ r.toNat → r.toNat ≤ 24 → read_gpr 64 r s' = read_gpr 64 r s)
    (h : Fixed target L s) : Fixed target L s' := fixed_frame hF hk h

theorem slow_tail {ins : PVM.Instr} {acc : Acc} (hacc : accOf ins = some acc) {L : Layout}
    {P : PVM.Program} {i : Nat} {gas : UInt64} {φ : PVM.Regs} {μ : PVM.Memory}
    (near : Bool) (E : Nat → Bool → BitVec 64) (base : BitVec 64)
    (hslow : SlowPathOK L E) (hi : i < 2 ^ 32)
    (hfit : near = true → bFits (E acc.n acc.w - callAt base acc) = true)
    {sx : ArmState} (hpc : read_pc sx = base + BitVec.ofNat 64 (4 * fastLen acc))
    (hasm : AsmAt sx (base + BitVec.ofNat 64 (4 * fastLen acc)) (slowCode near E base i acc))
    (hexit : ∀ k, k < slowLen near acc →
      base + BitVec.ofNat 64 (4 * (fastLen acc + k)) ≠ L.exitAddr)
    (hend : base + BitVec.ofNat 64 (4 * (fastLen acc + slowLen near acc)) = L.entryL (P.next i))
    (hfix : Fixed target L sx) (hregs : RegsRel target sx φ) (hmem : MemRel target L sx μ)
    (hgas : read_gpr 64 gasReg sx = gas.toBitVec)
    (h13 : read_gpr 64 (X 13) sx = BitVec.ofNat 64 (acc.addr φ % 2 ^ 32))
    (h15 : ∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) sx = v.toBitVec) :
    ∃ n, 0 < n ∧ Segment target L sx n ∧ MemPost L P i gas φ μ acc (target.isa.run n sx) := by
  have herr : read_err sx = StateError.None := hfix.2.2.2.2.2.2.2
  set h0 := base + BitVec.ofNat 64 (4 * fastLen acc) with hh0
  have hn := accOf_n hacc
  -- (1) X14 := ı
  have hl0 : (slowCode near E base i acc).length = slowLen near acc := slowCode_length ..
  obtain ⟨T1, G1, O1⟩ := (Track.start hpc).lo32 hasm herr (r := X 14) (by decide)
    (BitVec.ofNat 64 i) (by rw [hl0]; simp [slowLen]; omega) (by simp [slowCode]) (by simp [slowCode])
  have v14 : ((BitVec.ofNat 64 i).setWidth 32).setWidth 64 = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [v14] at G1
  -- (2) X15 := the store value
  obtain ⟨s2, T2, hm2, X13', X14', X15'⟩ : ∃ s2, Track sx h0 (2 + (argCode acc).length) s2 ∧
      True ∧ read_gpr 64 (X 13) s2 = BitVec.ofNat 64 (acc.addr φ % 2 ^ 32) ∧
      read_gpr 64 (X 14) s2 = BitVec.ofNat 64 i ∧
      (acc.w = true → read_gpr 64 (X 15) s2 = storeVal acc φ) := by
    rcases hk : acc.kind with ⟨d, sg⟩ | src | v
    · refine ⟨_, by simpa [argCode, hk] using T1, trivial, by rw [O1 _ (by decide), h13], G1,
        fun hw => by simp [Acc.w, hk] at hw⟩
    · have hw := regWrite_regStep (stepi (stepi sx)) (X 15)
        (read_gpr 64 (regMap src) (stepi (stepi sx)) >>> (0#6 : BitVec 6).toNat)
      rw [← exec_lsrImm _ _ _ _ (by decide) (regMap_ne_31 src)] at hw
      obtain ⟨T, G, O⟩ := T1.scratch hasm (by rw [hl0]; simp [slowLen, argCode, hk]; omega) herr
        (r := X 15) (by decide) (by simpa [slowCode, argCode, hk] using hw)
      refine ⟨_, by simpa [argCode, hk] using T, trivial, ?_, ?_, fun _ => ?_⟩
      · rw [O _ (by decide), O1 _ (by decide), h13]
      · rw [O _ (by decide), G1]
      · rw [G, O1 _ (regMap_ne_of_ge (k := src) (by decide) |>.symm |> fun h e => h e.symm)]
        simp only [storeVal, hk]; exact hregs src
    · refine ⟨_, by simpa [argCode, hk] using T1, trivial, by rw [O1 _ (by decide), h13], G1,
        fun _ => ?_⟩
      rw [O1 _ (by decide)]; simp only [storeVal, hk]; exact h15 v hk
  clear hm2
  have herr2 : read_err s2 = StateError.None := T2.err.trans herr
  -- (3) the call
  have hcallAt : callAt base acc = h0 + BitVec.ofNat 64 (4 * (2 + (argCode acc).length)) := by
    rw [hh0, add4]; simp only [callAt, Nat.add_assoc]
  have hpc2 : read_pc s2 = callAt base acc := by rw [T2.pc, hcallAt]
  have hasmC : AsmAt s2 (callAt base acc) (callCode near (callAt base acc) (E acc.n acc.w)) := by
    have := AsmAt.sub hasm (pre := [movz (X 14) 0 (chunk (BitVec.ofNat 64 i) 0),
      movk (X 14) 1 (chunk (BitVec.ofNat 64 i) 1)] ++ argCode acc)
      (ys := callCode near (callAt base acc) (E acc.n acc.w)) (post := fixCode acc)
      (by simp [slowCode, List.append_assoc])
    have h' := AsmAt.of_frame T2.frame this
    simp only [List.length_append, List.length_cons, List.length_nil] at h'
    rw [hcallAt]; rw [hcallAt] at h'
    convert h' using 2
  obtain ⟨S3, P3, L3, K3⟩ := call_block near hpc2 herr2 hasmC hfit
  set mC := (callCode near (callAt base acc) (E acc.n acc.w)).length with hmC
  set s3 := target.isa.run mC s2 with hs3
  have hF3 : Frame sx s3 := T2.frame.trans S3.frame
  have k3 : ∀ r : BitVec 5, (r.toNat < 13 ∨ (17 < r.toNat ∧ r.toNat < 30)) →
      read_gpr 64 r s3 = read_gpr 64 r sx := fun r hr => by
    rw [K3 r (fun e => by subst e; simp at hr) (fun e => by subst e; simp at hr)
      (fun e => by subst e; simp [linkReg] at hr)]
    exact T2.keep r (by omega)
  have hfix3 : Fixed target L s3 := fixed_frame hF3 (fun r h1 h2 => k3 r (.inr ⟨by omega, by omega⟩)) hfix
  have hregs3 : RegsRel target s3 φ := fun k => (k3 _ (.inl (regMap_lt k))).trans (hregs k)
  have hmem3 : MemRel target L s3 μ := memRel_frame hF3 hmem
  have hgas3 : read_gpr 64 gasReg s3 = gas.toBitVec := (k3 gasReg (by decide)).trans hgas
  have ha : acc.addr φ % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  -- (4) the slow path
  obtain ⟨m, hm0, seg3, hres⟩ := hslow acc.n acc.w hn s3 (acc.addr φ % 2 ^ 32) i gas φ μ
    (storeVal acc φ) _ ha hi P3 hfix3 hregs3 hmem3 hgas3
    (by rw [K3 _ (by decide) (by decide) (by decide)]; exact X13')
    (by rw [K3 _ (by decide) (by decide) (by decide)]; exact X14')
    (fun hw => by rw [K3 _ (by decide) (by decide) (by decide)]; exact X15' hw) L3
  -- the template part up to the stub
  have segA : Segment target L sx ((2 + (argCode acc).length) + mC) := by
    refine (seg_straight T2.straight fun k hk => ?_).trans ?_
    · rw [hh0, add4]; exact hexit _ (by rw [← hl0]; simp [slowCode] at hk ⊢; omega)
    · rw [T2.run]
      refine seg_straight S3 fun k hk => ?_
      rw [hcallAt, add4, hh0, add4]
      exact hexit _ (by
        have := callCode_length near (callAt base acc) (E acc.n acc.w)
        unfold slowLen; omega)
  have hrunA : target.isa.run ((2 + (argCode acc).length) + mC) sx = s3 := by
    rw [Isa.run_add, T2.run]
  unfold MemPost
  rw [accessExc_mod]
  rcases he : accessExc μ acc.w (acc.addr φ % 2 ^ 32) acc.n with _ | e <;> rw [he] at hres
  · obtain ⟨p4, fix4, fetch4, regs4, high4, memres⟩ := hres
    set s4 := target.isa.run m s3 with hs4
    set ret := callAt base acc + BitVec.ofNat 64 (4 * mC) with hret
    have hretE : ret = h0 + BitVec.ofNat 64 (4 * (2 + (argCode acc).length + mC)) := by
      rw [hret, hcallAt, add4]
    have hasmF : AsmAt s4 ret (fixCode acc) := by
      have := AsmAt.sub hasm (pre := [movz (X 14) 0 (chunk (BitVec.ofNat 64 i) 0),
        movk (X 14) 1 (chunk (BitVec.ofNat 64 i) 1)] ++ argCode acc ++
          callCode near (callAt base acc) (E acc.n acc.w)) (ys := fixCode acc) (post := [])
        (by simp [slowCode, List.append_assoc])
      have h' := AsmAt.of_fetch (fun x => (fetch4 x).trans (hF3.1 x)) this
      simp only [List.length_append, List.length_cons, List.length_nil] at h'
      rw [hretE]; convert h' using 2
    have herr4 : read_err s4 = StateError.None := fix4.2.2.2.2.2.2.2
    have h15f : ∀ d sg, acc.kind = .load d sg →
        read_gpr 64 (X 15) s4 = BitVec.ofNat 64 (PVM.Num.decodeLE (μ.readN (acc.addr φ) acc.n)) := by
      intro d sg hk
      have hw : acc.w = false := by simp [Acc.w, hk]
      rw [hw] at memres
      simp only [Bool.false_eq_true, if_false] at memres
      rw [memres.2, readN_mod]
    obtain ⟨S5, P5, H5, R5⟩ := fix_block hacc p4 herr4 hasmF regs4 h15f
    set mF := (fixCode acc).length with hmF
    refine ⟨(2 + (argCode acc).length) + mC + m + mF, by omega, ?_, ?_⟩
    · refine (segA.trans (hrunA ▸ seg3)).trans ?_
      rw [Isa.run_add, hrunA]
      refine seg_straight S5 fun k hk => ?_
      rw [hretE, hh0, add4, add4]
      exact hexit _ (by
        have := callCode_length near (callAt base acc) (E acc.n acc.w)
        unfold slowLen; omega)
    · rw [Isa.run_add, Isa.run_add, hrunA]
      have hF5 := S5.frame
      refine ⟨fixed_frame hF5 (fun r h1 h2 => H5 r (by omega)) fix4, ?_, ?_, R5, ?_⟩
      · show read_pc _ = L.entry true (P.next i)
        rw [P5, hretE, hh0, add4, add4, Layout.entry, if_pos rfl, ← hend]
        congr 2
        have := callCode_length near (callAt base acc) (E acc.n acc.w)
        unfold slowLen; omega
      · show read_gpr 64 gasReg _ = _
        rw [H5 _ (by decide), high4 _ (by decide) (by decide)]; exact hgas3
      · have hpost := memres
        unfold Acc.post
        rcases hk : acc.kind with ⟨d, sg⟩ | src | v
        · have hw : acc.w = false := by simp [Acc.w, hk]
          rw [hw] at hpost; simp only [Bool.false_eq_true, if_false] at hpost
          exact memRel_frame hF5 hpost.1
        · have hw : acc.w = true := by simp [Acc.w, hk]
          rw [hw] at hpost; simp only [if_true] at hpost
          dsimp only
          rw [← writeN_mod]
          simp only [storeVal, hk] at hpost
          exact memRel_frame hF5 hpost
        · have hw : acc.w = true := by simp [Acc.w, hk]
          rw [hw] at hpost; simp only [if_true] at hpost
          dsimp only
          rw [← writeN_mod]
          simp only [storeVal, hk] at hpost
          exact memRel_frame hF5 hpost
  · -- an exception: at the exit
    refine ⟨(2 + (argCode acc).length) + mC + m, by omega, segA.trans (hrunA ▸ seg3), ?_⟩
    rw [Isa.run_add, hrunA]; exact hres

/-! ## The fast tail -/

theorem fast_tail {ins : PVM.Instr} {acc : Acc} (hacc : accOf ins = some acc) {L : Layout}
    (hd : LayoutDisjoint L) {P : PVM.Program} {i : Nat} {gas : UInt64} {φ : PVM.Regs}
    {μ : PVM.Memory} (near : Bool) {s : ArmState} {here : BitVec 64} (hpc : read_pc s = here)
    (hasm : AsmAt s here [accessInst acc, bImm (BitVec.ofNat 26 (slowLen near acc + 1))])
    (hex0 : here ≠ L.exitAddr) (hex1 : here + 4#64 ≠ L.exitAddr)
    (hend : here + 4#64 + BitVec.ofNat 64 (4 * (slowLen near acc + 1)) = L.entryL (P.next i))
    (hfix : Fixed target L s) (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 (acc.addr φ % 2 ^ 32))
    (hpage : acc.addr φ % 2 ^ 32 % 4096 + acc.n ≤ 4096)
    (h15 : ∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) s = v.toBitVec)
    (hexc : accessExc μ acc.w (acc.addr φ) acc.n = none) :
    ∃ n, 0 < n ∧ Segment target L s n ∧ MemPost L P i gas φ μ acc (target.isa.run n s) := by
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2.2
  have D := access_step hacc hd hpc hfix hregs hmem h13 hpage h15
  have hs1 : stepi s = exec_inst (accessInst acc) s := step_asm hasm hpc herr
  rw [← hs1] at D
  have hsl : slowLen near acc + 1 < 2 ^ 24 := by
    unfold slowLen; have := callCode_length near 0 0
    cases near <;> simp [callCode, farJump, argCode, fixCode] <;>
      rcases acc.kind with ⟨_, _ | _⟩ | _ | _ <;> simp
  have hs2 : stepi (stepi s) = write_pc (here + 4#64 + BitVec.ofNat 64 (4 * (slowLen near acc + 1)))
      (stepi s) := by
    rw [step_asm (AsmAt.of_fetch D.fetch hasm.tail) D.pc (D.err.trans herr), exec_bImm, D.pc,
      imm26_off _ hsl]
  refine ⟨2, by omega, ?_, ?_⟩
  · show Segment target L s (1 + 1)
    refine (seg_one (hpc ▸ hex0) D.conf).trans ?_
    refine seg_one (by show read_pc (stepi s) ≠ _; rw [D.pc]; exact hex1) fun x _ => ?_
    show read_mem x (stepi (stepi s)) = read_mem x (stepi s)
    rw [hs2]; exact (Frame.write_pc _ _).2.1 x
  · show MemPost L P i gas φ μ acc (stepi (stepi s))
    unfold MemPost; rw [hexc]
    have hF : Frame (stepi s) (stepi (stepi s)) := hs2 ▸ Frame.write_pc _ _
    have hg : ∀ q, read_gpr 64 q (stepi (stepi s)) = read_gpr 64 q (stepi s) := fun q => by
      rw [hs2, read_gpr_write_pc]
    refine ⟨fixed_frame hF (fun r _ _ => hg r) D.fixed, ?_, ?_, fun k => (hg _).trans (D.regs k),
      memRel_frame hF D.mem⟩
    · show read_pc _ = L.entry true (P.next i)
      rw [hs2, read_pc_write_pc, Layout.entry, if_pos rfl, hend]
    · show read_gpr 64 gasReg _ = _
      rw [hg, D.high _ (by decide)]; exact hgas

/-! ## The template, block by block -/

theorem memCode_eq (near : Bool) (E : Nat → Bool → BitVec 64) (base : BitVec 64) (i : Nat)
    (acc : Acc) :
    memCode near E base i acc =
      (valCode acc ++ addrCode acc) ++
      (checkCode acc (fastLen acc - (preLen acc + (checkCode acc 0).length - 1)) ++
       (permCode acc (fastLen acc - (preLen acc + (checkCode acc 0).length +
          (permCode acc 0).length - 1)) ++
        ([accessInst acc, bImm (BitVec.ofNat 26 (slowLen near acc + 1))] ++
          slowCode near E base i acc))) := by
  simp [memCode, slowCode, List.append_assoc]

theorem memCode_length (near : Bool) (E : Nat → Bool → BitVec 64) (base : BitVec 64) (i : Nat)
    (acc : Acc) : (memCode near E base i acc).length = fastLen acc + slowLen near acc := by
  rw [memCode_eq]
  simp only [List.length_append, checkCode_length, permCode_length, slowCode_length,
    List.length_cons, List.length_nil]
  unfold fastLen preLen; omega

theorem fastLen_lt (acc : Acc) : fastLen acc < 64 := by
  unfold fastLen preLen checkCode permCode valCode addrCode
  split <;> split <;> (try split) <;> (try split) <;> simp [movConst]

theorem check_len (acc : Acc) (h : acc.n ≠ 1) : (checkCode acc 0).length = 4 := by
  simp [checkCode, h]

theorem check_len1 (acc : Acc) (h : acc.n = 1) : (checkCode acc 0).length = 0 := by
  simp [checkCode, h]

/-- The page check, or nothing for one octet. -/
theorem check_phase (acc : Acc) (hn : acc.n = 1 ∨ acc.n = 2 ∨ acc.n = 4 ∨ acc.n = 8) (δ : Nat)
    (hδ : δ < 2 ^ 18) (hδ' : (checkCode acc 0).length = 4 → δ + 3 = (checkCode acc 0).length + δ - 1)
    {s : ArmState} {here : BitVec 64} (hpc : read_pc s = here) (herr : read_err s = StateError.None)
    (hasm : AsmAt s here (checkCode acc δ)) {a : Nat} (ha : a < 2 ^ 32)
    (h13 : read_gpr 64 (X 13) s = BitVec.ofNat 64 a) :
    let c := (checkCode acc 0).length
    Straight s here c (target.isa.run c s) ∧ KeepsNonScratch s (target.isa.run c s) ∧
      Frame s (target.isa.run c s) ∧
      read_gpr 64 (X 13) (target.isa.run c s) = BitVec.ofNat 64 a ∧
      read_gpr 64 (X 15) (target.isa.run c s) = read_gpr 64 (X 15) s ∧
      read_pc (target.isa.run c s) =
        if a % 4096 + (acc.n - 1) < 4096 then here + BitVec.ofNat 64 (4 * c)
        else here + BitVec.ofNat 64 (4 * (c - 1 + δ)) := by
  intro c
  by_cases h1 : acc.n = 1
  · have hc : c = 0 := check_len1 acc h1
    rw [hc, show target.isa.run 0 s = s from rfl, if_pos (by omega)]
    exact ⟨Straight.zero hpc, fun _ _ => rfl, Frame.refl s, h13, rfl, by simp [hpc]⟩
  · have hc : c = 4 := check_len acc h1
    obtain ⟨S, K, F, G, G15, P⟩ := check_block acc h1 (by rcases hn with h | h | h | h <;> omega) δ hδ
      hpc herr hasm ha h13
    rw [hc]
    refine ⟨S, K, F, G, G15, ?_⟩
    rw [P]; split
    · rfl
    · rw [add4]

theorem keep_trans {s₁ s₂ s₃ : ArmState} (h₁ : KeepsNonScratch s₁ s₂) (h₂ : KeepsNonScratch s₂ s₃) :
    KeepsNonScratch s₁ s₃ := fun q hq => (h₂ q hq).trans (h₁ q hq)

/-- `AtPvm`'s facts survive a run that frames and keeps every non-scratch register. -/
theorem inv_keep {L : Layout} {s s' : ArmState} {φ : PVM.Regs} {μ : PVM.Memory} {gas : UInt64}
    (hF : Frame s s') (hK : KeepsNonScratch s s') (hfix : Fixed target L s)
    (hregs : RegsRel target s φ) (hmem : MemRel target L s μ)
    (hgas : read_gpr 64 gasReg s = gas.toBitVec) :
    Fixed target L s' ∧ RegsRel target s' φ ∧ MemRel target L s' μ ∧
      read_gpr 64 gasReg s' = gas.toBitVec :=
  ⟨fixed_frame hF (fun r h1 _ => hK r (.inr (by omega))) hfix,
    fun k => (hK _ (.inl (regMap_lt k))).trans (hregs k), memRel_frame hF hmem,
    (hK gasReg (by decide)).trans hgas⟩

/-! ## The obligation -/

/-- **The memory templates meet `MemTemplateOK`**: for every one of jam-lean's 30 memory rows,
    every context the compiler can produce and every state representing (ı, ϱ, ⊤, φ, μ), the
    template ends exactly where jam-lean's Ψ₁ (gas stage passed) says, writing only the region
    and the context block. -/
theorem memTemplateOK (B : Backend) (slowEntry : Layout → Nat → Bool → BitVec 64) :
    MemTemplateOK B slowEntry := by
  intro L P i c hrow hctx hexit _hstubs _hout hd hcont hslow hi hfit s gas φ μ hasm _hsa hat
  obtain ⟨acc, hacc⟩ := Option.isSome_iff_exists.mp hrow
  have hci : c.i = i := hctx.1
  have hcl : c.layout = L := hctx.2.1
  set near := decide (L.code.length ≤ 2 ^ 20) with hnear
  set base := L.entryL i with hbase
  have hemit : emitMem slowEntry c = memCode near (slowEntry L) base i acc := by
    simp [emitMem, hacc, hci, hcl, hnear, hbase]
  rw [hemit] at hasm hexit hcont
  have hdec : P.decode i = some c.ins := hctx.2.2.1
  have hmrow : Spec.Pvm.isMemRow c.ins = true := by rw [← accOf_isSome, hacc]; rfl
  have hterm : c.term = false := by
    rw [hctx.2.2.2.1]; exact isTerminator_of_memRow P i hdec hmrow
  have hcont' : c.contAddr = L.entryL (P.next i) := by
    rw [hctx.2.2.2.2.1, hterm]; rfl
  have hlen := memCode_length near (slowEntry L) base i acc
  have hend : base + BitVec.ofNat 64 (4 * (fastLen acc + slowLen near acc)) =
      L.entryL (P.next i) := by rw [← hlen, ← hcont, hcont']
  obtain ⟨hfix, hpc, hgas, hregs, hmem⟩ := hat
  replace hpc : read_pc s = base := hpc
  have herr : read_err s = StateError.None := hfix.2.2.2.2.2.2.2
  have hn := accOf_n hacc
  have hf := fastLen_lt acc
  rw [memCode_eq] at hasm
  set Vb := valCode acc ++ addrCode acc
  set Cb := checkCode acc (fastLen acc - (preLen acc + (checkCode acc 0).length - 1))
  set Pb := permCode acc (fastLen acc - (preLen acc + (checkCode acc 0).length +
    (permCode acc 0).length - 1))
  set Ab := [accessInst acc, bImm (BitVec.ofNat 26 (slowLen near acc + 1))]
  set Sb := slowCode near (slowEntry L) base i acc
  set p := preLen acc
  set cl := (checkCode acc 0).length
  set ql := (permCode acc 0).length
  set f := fastLen acc
  have hfdef : f = p + cl + ql + 2 := rfl
  have hql : 3 ≤ ql := by simp only [ql, permCode]; split <;> simp
  have hex : ∀ k, k < f + slowLen near acc → base + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr :=
    fun k hk => hexit k (by rw [hlen]; exact hk)
  have hfitN : near = true → bFits (slowEntry L acc.n acc.w - callAt base acc) = true := by
    intro hN; have := hfit acc hacc (by simpa [hnear] using hN)
    rwa [hci] at this
  -- block 1: the address
  obtain ⟨T1, A1, V1⟩ := addr_block acc hpc herr
    (by simpa using (AsmAt.sub hasm (pre := []) (ys := Vb) (post := Cb ++ (Pb ++ (Ab ++ Sb)))
      (by simp))) hregs
  set s1 := target.isa.run p s
  set a := acc.addr φ % 2 ^ 32 with ha_def
  have ha : a < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hpc1 := T1.pc
  -- block 2: the page check
  have hasm2 : AsmAt s1 (base + BitVec.ofNat 64 (4 * p)) Cb := by
    have := AsmAt.sub hasm (pre := Vb) (ys := Cb) (post := Pb ++ (Ab ++ Sb))
      (by simp only [List.append_assoc])
    exact AsmAt.of_frame T1.frame (by simpa [Vb, p, preLen] using this)
  obtain ⟨S2, K2, F2, G2, X2, P2⟩ := check_phase acc hn (f - (p + cl - 1)) (by omega) (fun _ => by omega)
    hpc1 (T1.err.trans herr) hasm2 ha A1
  set s2 := target.isa.run cl s1
  have hF2 : Frame s s2 := T1.frame.trans F2
  have hK2 : KeepsNonScratch s s2 := keep_trans T1.keep K2
  obtain ⟨fix2, regs2, mem2, gas2⟩ := inv_keep hF2 hK2 hfix hregs hmem hgas
  have err2 : read_err s2 = StateError.None := hF2.2.2.trans herr
  have seg12 : Segment target L s (p + cl) := by
    refine (seg_straight T1.straight fun k hk => hex k (by omega)).trans ?_
    exact seg_straight S2 fun k hk => by rw [add4]; exact hex _ (by omega)
  have run12 : target.isa.run (p + cl) s = s2 := by rw [Isa.run_add]
  have h15_2 : ∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) s2 = v.toBitVec := fun v hv => by
    rw [X2]; exact V1 v hv
  -- the slow tail from any state at the slow label
  have slow : ∀ (k : Nat) (sx : ArmState), Segment target L s k → target.isa.run k s = sx →
      Frame s sx → KeepsNonScratch s sx →
      read_pc sx = base + BitVec.ofNat 64 (4 * f) →
      read_gpr 64 (X 13) sx = BitVec.ofNat 64 a →
      (∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) sx = v.toBitVec) →
      ∃ n, 0 < n ∧ Segment target L s n ∧
        InstrPost target L P i gas φ μ (target.isa.run n s) := by
    intro k sx segk runk hFx hKx hpcx h13x h15x
    obtain ⟨fixx, regsx, memx, gasx⟩ := inv_keep hFx hKx hfix hregs hmem hgas
    have hasmS : AsmAt sx (base + BitVec.ofNat 64 (4 * f)) (slowCode near (slowEntry L) base i acc) := by
      have := AsmAt.sub hasm (pre := Vb ++ (Cb ++ (Pb ++ Ab))) (ys := Sb) (post := [])
        (by simp only [List.append_assoc, List.append_nil])
      have h' := AsmAt.of_frame hFx this
      simp only [Vb, Cb, Pb, Ab, List.length_append, checkCode_length, permCode_length,
        List.length_cons, List.length_nil] at h'
      convert h' using 3
      simp only [f, fastLen, preLen]; omega
    obtain ⟨n, hn0, segn, post⟩ := slow_tail hacc near (slowEntry L) base hslow hi hfitN hpcx hasmS
      (fun k hk => hex _ (by omega)) hend fixx regsx memx gasx h13x h15x
    exact ⟨k + n, by omega, segk.trans (runk ▸ segn),
      by rw [Isa.run_add, runk]; exact instrPost_of_memPost hdec hacc post⟩
  by_cases hpage : a % 4096 + (acc.n - 1) < 4096
  · rw [if_pos hpage] at P2
    rw [add4] at P2
    -- block 3: the permission
    have hasm3 : AsmAt s2 (base + BitVec.ofNat 64 (4 * (p + cl))) Pb := by
      have := AsmAt.sub hasm (pre := Vb ++ Cb) (ys := Pb) (post := Ab ++ Sb)
        (by simp only [List.append_assoc])
      have h' := AsmAt.of_frame hF2 this
      simp only [Vb, Cb, List.length_append, checkCode_length] at h'
      convert h' using 3
      simp only [p, cl, preLen]
    obtain ⟨S3, K3, F3, G3, X3, P3⟩ := perm_block acc (f - (p + cl + ql - 1)) (by omega) P2 err2 hasm3
      fix2 mem2 ha (by rw [G2])
    rw [permCode_length] at S3 K3 F3 G3 X3 P3
    set s3 := target.isa.run ql s2
    have hF3 : Frame s s3 := hF2.trans F3
    have hK3 : KeepsNonScratch s s3 := keep_trans hK2 K3
    have seg3 : Segment target L s (p + cl + ql) :=
      seg12.trans (run12 ▸ seg_straight S3 fun k hk => by rw [add4]; exact hex _ (by omega))
    have run3 : target.isa.run (p + cl + ql) s = s3 := by rw [Isa.run_add, run12]
    have h15_3 : ∀ v, acc.kind = .storeImm v → read_gpr 64 (X 15) s3 = v.toBitVec := fun v hv => by
      rw [X3]; exact h15_2 v hv
    by_cases hperm : Spec.Pvm.accessible μ acc.w a
    · -- the fast path
      rw [if_pos hperm, add4] at P3
      obtain ⟨fix3, regs3, mem3, gas3⟩ := inv_keep hF3 hK3 hfix hregs hmem hgas
      have hasm4 : AsmAt s3 (base + BitVec.ofNat 64 (4 * (p + cl + ql))) Ab := by
        have := AsmAt.sub hasm (pre := Vb ++ (Cb ++ Pb)) (ys := Ab) (post := Sb)
          (by simp only [List.append_assoc])
        have h' := AsmAt.of_frame hF3 this
        simp only [Vb, Cb, Pb, List.length_append, checkCode_length, permCode_length] at h'
        convert h' using 3; simp only [p, preLen]; omega
      have hexc : accessExc μ acc.w (acc.addr φ) acc.n = none := by
        rw [accessExc_mod, accessExc_twoPage _ _ _ _ (by rcases hn with h | h | h | h <;> omega)
          (by rcases hn with h | h | h | h <;> omega)]
        rw [← ha_def, Nat.mod_eq_of_lt ha]
        have h2 : Spec.Pvm.accessible μ acc.w ((a + acc.n - 1) % 2 ^ 32) =
            Spec.Pvm.accessible μ acc.w a :=
          Spec.Pvm.accessible_of_page μ acc.w (by omega)
        rw [h2, hperm]; rfl
      obtain ⟨n, hn0, segn, post⟩ := fast_tail hacc hd near P3 hasm4
        (hex _ (by omega)) (by rw [add4_one]; exact hex _ (by omega))
        (by rw [add4_one, add4, ← hend]; congr 2; omega) fix3 regs3 mem3 gas3
        (by rw [G3]) (by omega) h15_3 hexc
      exact ⟨p + cl + ql + n, by omega, seg3.trans (run3 ▸ segn),
        by rw [Isa.run_add, run3]; exact instrPost_of_memPost hdec hacc post⟩
    · -- permission denied: the slow path
      rw [if_neg hperm, add4, add4] at P3
      exact slow (p + cl + ql) s3 seg3 run3 hF3 hK3 (by rw [P3]; congr 2; omega)
        (by rw [G3]) h15_3
  · -- straddles a page or wraps: the slow path
    rw [if_neg hpage, add4] at P2
    exact slow (p + cl) s2 seg12 run12 hF2 hK2
      (by rw [P2]; congr 2; have := check_len acc (by intro h; rw [h] at hpage; omega); omega)
      G2 h15_2

end Recomp.Arm64.Mem
