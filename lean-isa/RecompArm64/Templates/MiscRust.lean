import RecompArm64.Templates.MiscCharge
import RecompArm64.Templates.MiscCodeSub
import RecompArm64.Encode
import Refines.JamRecompArm64.Misc
import Refines.JamRecompArm64.Backend
import Refines.JamRecompArm64.Templates

/-!
# The Rust stub group emits the proved assembly (group 2d)

* `stubs_wf`, `stubs_lnsym`: every instruction of the Rust stubs (`Refines.JamRecompArm64.Misc.stubsList`)
  is well formed and decodes (`lnsymOf`) to `callAsm ++ panicAsm ++ exitAsm`.
-/

namespace Recomp.Arm64.MiscRust

open Aeneas Aeneas.Std Result jam_recomp_arm64 Refines.JamRecompArm64 Recomp.Arm64 Recomp.Arm64.Misc

/-- The decoded LNSym instruction of an encoder instruction, when it is well formed. -/
def lnsymOpt (x : encode.Inst) : Option ArmInst :=
  if h : x.WF then some (RecompArm64.Encode.lnsymOf ⟨x, h⟩) else none

theorem stubs_lnsym :
    Misc.stubsList.map lnsymOpt = (callAsm ++ panicAsm ++ exitAsm).map some := by
  simp [Misc.stubsList, Misc.callList, Misc.panicList, Misc.exitList, Misc.ctxI, Misc.movI,
    lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf, callAsm, panicAsm, exitAsm, callLd,
    exitSt1, exitSt2, ldrP, strP, ldrCtx, strCtx, ldstX, movz, lsrImm, brReg,
    Encode.sizeBv, Encode.ldstBv, Encode.regBv, Encode.movBv, Encode.hwBv, Encode.sfBv,
    Encode.logicBv, Encode.shiftBv, Encode.bitBv, Encode.brBv, X]

/-! ## Well-formed instruction lists -/

/-- An encoder instruction with its well-formedness, when it holds. -/
def wfOf (x : encode.Inst) : Option Encode.WfInst :=
  if h : x.WF then some ⟨x, h⟩ else none

theorem filterMap_wfOf (l : List encode.Inst) (L : List ArmInst) (h : l.map lnsymOpt = L.map some) :
    (l.filterMap wfOf).map RecompArm64.Encode.lnsymOf = L ∧ (l.filterMap wfOf).map Subtype.val = l := by
  induction l generalizing L with
  | nil => cases L <;> simp_all
  | cons x l ih =>
    cases L with
    | nil => simp at h
    | cons y L =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hx, hl⟩ := h
      unfold lnsymOpt at hx
      split at hx
      · rename_i hw
        simp only [Option.some.injEq] at hx
        obtain ⟨ih1, ih2⟩ := ih L hl
        simp [wfOf, hw, hx, ih1, ih2]
      · simp at hx

theorem okOr_ok {α : Type} (a d : α) : okOr (ok a) d = a := by
  have h : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  rw [okOr, dite_cond_eq_true (eq_true h)]
  exact (Result.ok_injective (Classical.choose_spec h)).symm

/-- The bytes of well-formed instructions. -/
def wfBytes (xs : List Encode.WfInst) : List (BitVec 8) :=
  (xs.map fun x => Encode.encWord x.1).flatMap Recomp.Arm64.leBytes

theorem bytesOf_eq (v : alloc.vec.Vec encode.Inst) (ws : List Encode.WfInst)
    (h : ws.map Subtype.val = v.val) : bytesOf v = wfBytes ws := by
  simp only [bytesOf, wfBytes, ← h, List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro x _
  obtain ⟨w, hw1, hw2⟩ := Encode.encode_spec x.1 x.2
  simp [hw1, okOr_ok, hw2, Refines.JamRecompArm64.leBytes, Recomp.Arm64.leBytes]

theorem wfBytes_append (xs ys : List Encode.WfInst) : wfBytes (xs ++ ys) = wfBytes xs ++ wfBytes ys := by
  simp [wfBytes]

theorem wfBytes_length (xs : List Encode.WfInst) : (wfBytes xs).length = 4 * xs.length := by
  rw [wfBytes, length_flatMap_leBytes]; simp

/-- Installed well-formed instructions decode to their LNSym images. -/
theorem asmAt_wf {s : ArmState} {a : BitVec 64} {xs : List Encode.WfInst}
    (h : CodeAt s a (wfBytes xs)) : AsmAt s a (xs.map RecompArm64.Encode.lnsymOf) :=
  asmAt_of_codeAt RecompArm64.Encode.lnsymOf (fun x => Encode.encWord x.1)
    RecompArm64.Encode.decode_encWord h

/-- A prefix of installed code is installed. -/
theorem codeAt_prefix {s : ArmState} {a : BitVec 64} {bs rest : List (BitVec 8)}
    (h : CodeAt s a (bs ++ rest)) (h4 : bs.length % 4 = 0) : CodeAt s a bs := by
  refine ⟨h4, fun k hk => ?_⟩
  rw [h.2 k (by simp; omega)]
  congr 1
  simp only [leWord, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
    List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

/-! ## The stubs -/

/-- The Rust stubs, as well-formed instructions. -/
noncomputable def stubsWf : List Encode.WfInst := Misc.stubsList.filterMap wfOf

theorem stubsWf_lnsym : stubsWf.map RecompArm64.Encode.lnsymOf = callAsm ++ panicAsm ++ exitAsm :=
  (filterMap_wfOf _ _ stubs_lnsym).1

theorem stubsWf_val : stubsWf.map Subtype.val = Misc.stubsList := (filterMap_wfOf _ _ stubs_lnsym).2

theorem stubsWf_length : stubsWf.length = 39 := by
  have := congrArg List.length stubsWf_val
  simp only [List.length_map] at this
  rw [this]; rfl

theorem emit_stubs_loop_eq (v w : alloc.vec.Vec encode.Inst) (k : Usize)
    (hfit : v.length + (w.length - k.val) ≤ Usize.max) :
    ∃ r, templates.emit_stubs_loop v w k = ok r ∧ r.val = v.val ++ w.val.drop k.val := by
  unfold templates.emit_stubs_loop
  dsimp only
  split
  · rename_i hk
    rw [alloc.vec.Vec.index_slice_index]
    obtain ⟨x, hx, hxv⟩ := Misc.spec_eq (alloc.vec.Vec.index_usize_spec w k (by scalar_tac))
    obtain ⟨v1, hv1, hv1v⟩ := Misc.spec_eq (alloc.vec.Vec.push_spec v x (by scalar_tac))
    obtain ⟨k1, hk1, hk1v⟩ := Misc.spec_eq (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := emit_stubs_loop_eq v1 w k1 (by simp [alloc.vec.Vec.length] at *; scalar_tac)
    refine ⟨r, by simp [hx, hv1, hk1, hr], ?_⟩
    have hlt : k.val < w.val.length := by scalar_tac
    rw [hrv, hv1v, hk1v, hxv, List.drop_eq_getElem_cons hlt]
    simp
  · refine ⟨v, rfl, ?_⟩
    have : w.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by w.length - k.val
decreasing_by scalar_decr_tac

/-- **The backend's stub bytes start with the stub group's.** -/
theorem stubs_bytes (L : RecompilerCore.Layout) :
    ∃ rest, arm64Backend.stubs L = wfBytes stubsWf ++ rest := by
  obtain ⟨n, hn, hnb⟩ := Refines.JamRecompArm64.mem_slow_len_ok
  obtain ⟨w, hw, hwl⟩ := Refines.JamRecompArm64.spec_eq_ok
    (Refines.JamRecompArm64.mem_slow_emit_len (nearOf L) n hn)
  obtain ⟨h0, hv⟩ := Misc.emit_stubs_eq (nearOf L)
  obtain ⟨r, hr, hrv⟩ := emit_stubs_loop_eq (alloc.vec.Vec.from Misc.stubsList h0) w 0#usize
    (by have h39 : (alloc.vec.Vec.from Misc.stubsList h0).length = 39 := rfl
        have hwl' : w.length = n.val := hwl
        simp only [Refines.JamRecompArm64.maxLen] at hnb
        rw [h39, hwl']; scalar_tac)
  have he : templates.emit_stubs (nearOf L) = ok r := by
    simp [templates.emit_stubs, hv, hw, hr]
  refine ⟨bytesOf w, ?_⟩
  simp only [arm64Backend, he, okOr_ok]
  rw [← bytesOf_eq (alloc.vec.Vec.from Misc.stubsList h0) stubsWf stubsWf_val]
  simp only [bytesOf, hrv, List.flatMap_append]
  rfl

/-! ## The stubs, installed -/

theorem stubs_length_ge (L : RecompilerCore.Layout) : 156 ≤ (arm64Backend.stubs L).length := by
  obtain ⟨rest, h⟩ := stubs_bytes L
  rw [h, List.length_append, wfBytes_length, stubsWf_length]; omega

/-- With the stubs at the start of the code, any state with the code installed has the stub
    group's instructions at `codeBase`. -/
theorem stubs_asm (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L)
    (s : ArmState) (hc : CodeAt s L.codeBase L.code) :
    AsmAt s L.codeBase (callAsm ++ panicAsm ++ exitAsm) := by
  obtain ⟨off, hoff, -, -, hle, htake⟩ := hst
  have hlen := stubs_length_ge L
  have h0 : off = 0 := by
    have h1 : (BitVec.ofNat 64 off) = 0#64 := by
      have := congrArg (· - L.codeBase) hoff
      simpa using this.symm
    have h2 : off < 2 ^ 64 := by have := hx.1; omega
    have := congrArg BitVec.toNat h1
    simp at this; omega
  subst h0
  obtain ⟨rest, hr⟩ := stubs_bytes L
  have hcode : L.code = wfBytes stubsWf ++ (rest ++ L.code.drop (arm64Backend.stubs L).length) := by
    rw [List.drop_zero] at htake
    rw [← List.append_assoc, ← hr]
    conv_lhs => rw [← List.take_append_drop (arm64Backend.stubs L).length L.code]
    rw [htake]
  rw [hcode] at hc
  rw [← stubsWf_lnsym]
  exact asmAt_wf (codeAt_prefix hc (by rw [wfBytes_length]; omega))

theorem stub_addr_ne (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L)
    (k : Nat) (hk : k < 39) : L.codeBase + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr :=
  exitClear hst hx k (by have := stubs_length_ge L; omega)

/-- **The exit stub meets its contract** (`ExitOK`), at stub offset 76. -/
theorem exitOK_holds (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L)
    (hd : RecompilerCore.LayoutDisjoint L) : ExitOK L (L.codeBase + 76#64) := by
  intro s r hpc hF hR hM hg h13 h14 h15 hch
  have ha := asm_drop (stubs_asm L hst hx s hF.1) 19
  rw [show (callAsm ++ panicAsm ++ exitAsm).drop 19 = exitAsm from rfl,
    show BitVec.ofNat 64 (4 * 19) = 76#64 from rfl] at ha
  refine exit_ok L _ hd (fun k hk => ?_) s r hpc ha hF hR hM hg h13 h14 h15 hch
  rw [BitVec.add_assoc, show (76#64 : BitVec 64) + BitVec.ofNat 64 (4 * k) =
    BitVec.ofNat 64 (4 * (19 + k)) by apply BitVec.eq_of_toNat_eq; simp; omega]
  exact stub_addr_ne L hst hx _ (by omega)

/-- **The panic stub meets its contract** (`PanicOK`), at stub offset 64. -/
theorem panicOK_holds (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L)
    (hd : RecompilerCore.LayoutDisjoint L) : PanicOK L (L.codeBase + 64#64) := by
  intro s gas φ μ hpc hF hR hM hg
  have ha := asm_drop (stubs_asm L hst hx s hF.1) 16
  rw [show (callAsm ++ panicAsm ++ exitAsm).drop 16 = panicAsm ++ exitAsm from rfl,
    show BitVec.ofNat 64 (4 * 16) = 64#64 from rfl] at ha
  refine panic_ok L _ hd (fun k hk => ?_) s gas φ μ hpc ha hF hR hM hg
  rw [BitVec.add_assoc, show (64#64 : BitVec 64) + BitVec.ofNat 64 (4 * k) =
    BitVec.ofNat 64 (4 * (16 + k)) by apply BitVec.eq_of_toNat_eq; simp; omega]
  exact stub_addr_ne L hst hx _ (by omega)

theorem stub_offsets_dispatch :
    templates.stub_offsets = ok ⟨64#u64, 76#u64, 156#u64, 0#u64⟩ := by
  simp only [templates.stub_offsets, Refines.JamRecompArm64.stub_offsets_eq, Misc.stubs_len_eq,
    bind_ok, lift]
  rw [Misc.mul64_eq 4#u64 (UScalar.cast UScalarTy.U64 39#usize) 156#u64 (by simp)]
  simp only [bind_ok]

theorem panicStub_eq (L : RecompilerCore.Layout) : arm64Backend.panicStub L = L.codeBase + 64#64 := by
  simp only [arm64Backend, stubsConst, stub_offsets_dispatch, okOr_ok]
  rfl

/-- **The ARM64 backend meets `StubsOK`**: the panic stub, entered as an entry, exits ☇; the
    entry stub, from `Called`, reaches `AtPvm`. No hypotheses. -/
theorem stubsOK : RecompilerCore.StubsOK target arm64Backend := by
  refine ⟨fun L s i gas ch φ μ hst hx hd _ _ hent hat => ?_, fun L hcall hst hx hd _ => ?_⟩
  · obtain ⟨hF, hpc, hg, hR, hM⟩ := hat
    exact panicOK_holds L hst hx hd s gas φ μ (hpc.trans (hent.trans (panicStub_eq L))) hF hR hM hg
  · intro s i gas ch φ μ hC
    have hpc : read_pc s = L.codeBase := hC.2.1.trans hcall
    exact call_ok L L.codeBase (fun k hk => stub_addr_ne L hst hx k (by omega)) s i gas ch φ μ hpc
      (stubs_asm L hst hx s hC.1.1).append_left.append_left hC

/-! ## The charge sequence -/

macro "lnsym_simp" : tactic => `(tactic| simp [lnsymOpt, encode.Inst.WF, RecompArm64.Encode.lnsymOf,
  Refines.JamRecompArm64.Misc.chargeHead, Refines.JamRecompArm64.Misc.chargeOog,
  Refines.JamRecompArm64.Misc.movI, Recomp.Arm64.Misc.chargeHead, Recomp.Arm64.Misc.chargeOog, farAsm, adr16, movz, movk,
  cmpReg, subReg, addReg, bCond, bImm, brReg, Encode.Imm6_zero_val,
  Encode.sizeBv, Encode.ldstBv, Encode.regBv, Encode.movBv, Encode.hwBv, Encode.sfBv,
  Encode.logicBv, Encode.shiftBv, Encode.bitBv, Encode.brBv, Encode.condBv, Encode.addShiftBv, X])

theorem head_lnsym (c0 c1 c2 c3 : Std.U16) (bw : encode.Imm19) (cost : BitVec 64)
    (h0 : c0.bv = cost.extractLsb' 0 16) (h1 : c1.bv = cost.extractLsb' 16 16)
    (h2 : c2.bv = cost.extractLsb' 32 16) (h3 : c3.bv = cost.extractLsb' 48 16)
    (hb : bw.val < 2 ^ 19) :
    (Refines.JamRecompArm64.Misc.chargeHead c0 c1 c2 c3 bw).map lnsymOpt =
      (Recomp.Arm64.Misc.chargeHead cost (BitVec.ofNatLT bw.val hb)).map some := by
  lnsym_simp
  exact ⟨h0, h1, h2, h3, hb⟩

theorem low16 (i : Nat) (k : Nat) (hk : k + 16 ≤ 32) :
    (BitVec.ofNat 32 i).extractLsb' k 16 = (BitVec.ofNat 64 i).extractLsb' k 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  have h1 : decide (k + j < 32) = true := by simp; omega
  have h2 : decide (k + j < 64) = true := by simp; omega
  rw [h1, h2]

theorem oog_lnsym (i0 i1 : Std.U16) (i : Nat)
    (h0 : i0.bv = (BitVec.ofNat 32 i).extractLsb' 0 16) (h1 : i1.bv = (BitVec.ofNat 32 i).extractLsb' 16 16) :
    (Refines.JamRecompArm64.Misc.chargeOog i0 i1).map lnsymOpt = (Recomp.Arm64.Misc.chargeOog i).map some := by
  lnsym_simp
  exact ⟨by rw [h0, low16 i 0 (by omega)], by rw [h1, low16 i 16 (by omega)]⟩

theorem jump_lnsym_far (xs : List encode.Inst) (f t : Std.U64) (h : Refines.JamRecompArm64.Misc.JumpList false f t xs) :
    xs.map lnsymOpt = (farAsm (t.bv - f.bv)).map some := by
  obtain ⟨c0, c1, c2, c3, rfl, e0, e1, e2, e3⟩ := h
  lnsym_simp
  exact ⟨e0, e1, e2, e3⟩

theorem jump_lnsym_near (xs : List encode.Inst) (f t : Std.U64) (h : Refines.JamRecompArm64.Misc.JumpList true f t xs) :
    ∃ (b : BitVec 26), xs.map lnsymOpt = [bImm b].map some ∧ b.toNat = ((t.bv - f.bv).toNat / 4) % 2 ^ 26 := by
  obtain ⟨imm, rfl, hv⟩ := h
  refine ⟨BitVec.ofNatLT imm.val (by rw [hv]; exact Nat.mod_lt _ (by decide)), ?_, by simp [hv]⟩
  lnsym_simp
  rw [hv]; exact Nat.mod_lt _ (by decide)

theorem near_jump_ok (s : ArmState) (a t : BitVec 64) (b : BitVec 26) (hasm : AsmAt s a [bImm b])
    (hb : b.toNat = ((t - a).toNat / 4) % 2 ^ 26) (h4 : (t - a).toNat % 4 = 0)
    (hr : ((t - a).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28) : JumpOK s a t 1 := by
  refine jumpOK_near s a t b hasm ?_
  rw [← Encode.sext26 (t - a) h4 hr]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [hb, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem near_range (cb x y : BitVec 64) (hx : x.toNat < 2 ^ 21) (hy : y.toNat < 2 ^ 21)
    (hx4 : x.toNat % 4 = 0) (hy4 : y.toNat % 4 = 0) :
    ((cb + y) - (cb + x)).toNat % 4 = 0 ∧ (((cb + y) - (cb + x)).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28 := by
  rw [show (cb + y) - (cb + x) = y - x by bv_omega]
  simp only [BitVec.toNat_sub]
  omega

/-- Four consecutive pieces of installed Rust instructions, decoded. -/
theorem pieces_asm (s : ArmState) (a : BitVec 64) (A B C D : List encode.Inst)
    (A' B' C' D' : List ArmInst) (h : (A ++ B ++ C ++ D).length ≤ Usize.max)
    (hA : A.map lnsymOpt = A'.map some) (hB : B.map lnsymOpt = B'.map some)
    (hC : C.map lnsymOpt = C'.map some) (hD : D.map lnsymOpt = D'.map some)
    (hc : CodeAt s a (bytesOf (alloc.vec.Vec.from (A ++ B ++ C ++ D) h))) :
    AsmAt s a A' ∧ AsmAt s (a + BitVec.ofNat 64 (4 * A'.length)) B' ∧
      AsmAt s (a + BitVec.ofNat 64 (4 * (A'.length + B'.length))) C' ∧
      AsmAt s (a + BitVec.ofNat 64 (4 * (A'.length + B'.length + C'.length))) D' := by
  have hall : (A ++ B ++ C ++ D).map lnsymOpt = (A' ++ B' ++ C' ++ D').map some := by
    simp only [List.map_append, hA, hB, hC, hD]
  obtain ⟨h1, h2⟩ := filterMap_wfOf _ _ hall
  rw [bytesOf_eq (alloc.vec.Vec.from (A ++ B ++ C ++ D) h) _ (by rw [h2, alloc.vec.Vec.from_val])] at hc
  have ha := asmAt_wf hc
  rw [h1] at ha
  refine ⟨ha.append_left.append_left.append_left, ?_, ?_, ?_⟩
  · have := asm_drop ha A'.length
    rw [show A' ++ B' ++ C' ++ D' = A' ++ (B' ++ (C' ++ D')) by simp, List.drop_left' rfl] at this
    exact this.append_left
  · have := asm_drop ha (A'.length + B'.length)
    rw [show A' ++ B' ++ C' ++ D' = (A' ++ B') ++ (C' ++ D') by simp,
      List.drop_left' (by simp)] at this
    exact this.append_left
  · have := asm_drop ha (A'.length + B'.length + C'.length)
    rw [List.drop_left' (by simp; omega)] at this
    exact this

theorem asm_at_off {s : ArmState} {a : BitVec 64} {xs : List ArmInst} {n m : Nat} (h : n = m)
    (ha : AsmAt s (a + BitVec.ofNat 64 n) xs) : AsmAt s (a + BitVec.ofNat 64 m) xs := h ▸ ha

/-- **The charge sequence, at its charging entry** (the body of `chargeTemplateOK`). The charging
    entry is 4-aligned because `CodeHas` places code at 4-aligned offsets. -/
theorem chargeTemplateOK_of (L : RecompilerCore.Layout) (i cost : Nat) (hcost : cost < 2 ^ 64)
    (hCH : L.CodeHas (L.entryC i) (arm64Backend.emitCharge L i cost))
    (hst : L.CodeHas (arm64Backend.stubBase L) (arm64Backend.stubs L))
    (hx : RecompilerCore.ExitOutsideCode L) (hd : RecompilerCore.LayoutDisjoint L)
    (hi : i < 2 ^ 32) (hin : L.InCode (L.entryL i))
    (s : ArmState) (gas : UInt64) (φ : PVM.Regs) (μ : PVM.Memory)
    (hc : target.isa.CodeAt s (L.entryC i) (arm64Backend.emitCharge L i cost))
    (hat : RecompilerCore.AtPvm target L s i gas false φ μ) :
    ∃ n, 0 < n ∧ RecompilerCore.Segment target L s n ∧
      (cost ≤ gas.toNat →
        RecompilerCore.AtPvm target L (target.isa.run n s) i (UInt64.ofNat (gas.toNat - cost)) true φ μ) ∧
      (gas.toNat < cost →
        RecompilerCore.AtExit target L (target.isa.run n s) ⟨.oog, i, gas, false, φ, μ⟩) := by
  obtain ⟨c0, c1, c2, c3, i0, i1, bw, f1, f2, j1, j2, h, hc0, hc1, hc2, hc3, hi0, hi1, hbw, hf1, hf2,
    hj1, hj2, he⟩ := Refines.JamRecompArm64.Misc.emit_charge_eq ⟨BitVec.ofNat 64 cost⟩ (chargeCtxOf L i)
  set jl := if nearOf L then 1 else 7 with hjl
  have hl1 : j1.length = jl := hj1.length
  have hl2 : j2.length = jl := hj2.length
  have hbwlt : bw.val < 2 ^ 19 := by
    simp only [chargeCtxOf] at hbw; rw [hbw]; by_cases hn : nearOf L = true <;> simp [hn]
  set H := Refines.JamRecompArm64.Misc.chargeHead c0 c1 c2 c3 bw
  set O := Refines.JamRecompArm64.Misc.chargeOog i0 i1
  have hH := head_lnsym c0 c1 c2 c3 bw (BitVec.ofNat 64 cost) hc0 hc1 hc2 hc3 hbwlt
  have hO := oog_lnsym i0 i1 i hi0 hi1
  -- the bytes are the encodings of well-formed instructions
  have hemit : arm64Backend.emitCharge L i cost = bytesOf (alloc.vec.Vec.from (H ++ j1 ++ O ++ j2) h) := by
    simp only [arm64Backend, templates.emit_charge, he, okOr_ok]; rfl
  -- the charging entry and the code offsets
  set cb := L.codeBase
  set eC := L.entryC i
  set eL := L.entryL i
  have hcl : (arm64Backend.emitCharge L i cost).length = 4 * (11 + 2 * jl) := by
    rw [hemit, bytesOf]; simp [H, O, hl1, hl2, Refines.JamRecompArm64.Misc.chargeHead,
      Refines.JamRecompArm64.Misc.chargeOog, Refines.JamRecompArm64.leBytes]; omega
  obtain ⟨offC, heC, hoffC4, -, hoffC, -⟩ := id hCH
  have hxl := hx.1
  have hoffC' : (eC - cb).toNat = offC := by
    rw [heC, show cb + BitVec.ofNat 64 offC - cb = BitVec.ofNat 64 offC by
      rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat]; omega
  have hf1' : f1.bv = (eC - cb) + 28#64 := by rw [hf1]; rfl
  have hcont : (chargeCtxOf L i).cont.bv = eL - cb := rfl
  have hexit : (chargeCtxOf L i).stubs.exit.bv = 76#64 := by
    simp only [chargeCtxOf, stubsConst, stub_offsets_dispatch, okOr_ok]; rfl
  have hst' : L.CodeHas L.codeBase (arm64Backend.stubs L) := hst
  have hE := exitOK_holds L hst' hx hd
  have hxk : ∀ k, k < 11 + 2 * jl → eC + BitVec.ofNat 64 (4 * k) ≠ L.exitAddr := fun k hk =>
    exitClear hCH hx k (by rw [hcl]; omega)
  have hc' : CodeAt s eC (bytesOf (alloc.vec.Vec.from (H ++ j1 ++ O ++ j2) h)) := hemit ▸ hc
  have hnear : (chargeCtxOf L i).near = nearOf L := rfl
  rw [hnear] at hj1 hj2 hbw hf2
  have hH7 : (chargeHead (BitVec.ofNat 64 cost) (BitVec.ofNatLT bw.val hbwlt)).length = 7 := rfl
  have hO4 : (Recomp.Arm64.Misc.chargeOog i).length = 4 := rfl
  have heC' : eC = cb + BitVec.ofNat 64 offC := heC
  have hoff4 : offC % 4 = 0 := hoffC4
  cases hn : nearOf L
  · -- far: both jumps in the long form
    rw [hn] at hj1 hj2 hbw hf2
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hjl hxk
    have hJ1 := jump_lnsym_far j1 f1 _ hj1
    have hJ2 := jump_lnsym_far j2 f2 _ hj2
    obtain ⟨aH, aJ1, aO, aJ2⟩ := pieces_asm s eC H j1 O j2 _ _ _ _ h hH hJ1 hO hJ2 hc'
    simp only [hH7, hO4, farAsm, List.length_cons, List.length_nil] at aJ1 aO aJ2
    have d1 : (chargeCtxOf L i).cont.bv - f1.bv = eL - (eC + BitVec.ofNat 64 (4 * 7)) := by
      rw [hcont, hf1', show BitVec.ofNat 64 (4 * 7) = 28#64 from rfl]; bv_omega
    have d2 : (chargeCtxOf L i).stubs.exit.bv - f2.bv =
        (cb + 76#64) - (eC + BitVec.ofNat 64 (28 + 4 * 7 + 16)) := by
      have hat' : (chargeCtxOf L i).at.bv = eC - cb := rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hf2
      rw [hexit, hf2, hat', show BitVec.ofNat 64 (28 + 4 * 7 + 16) = 72#64 from rfl]
      bv_omega
    rw [d1] at aJ1
    rw [d2] at aJ2
    have J1 := jumpOK_far s _ _ aJ1
    have J2 := jumpOK_far s (eC + BitVec.ofNat 64 (28 + 4 * 7 + 16)) (cb + 76#64)
      (asm_at_off (by omega) aJ2)
    have hb9 : bw.val = 9 := hbw
    obtain ⟨n, hn0, hseg, h1, h2⟩ := Recomp.Arm64.Misc.charge_ok L i cost hcost hi 7
      (BitVec.ofNatLT bw.val hbwlt)
      (by rw [show BitVec.ofNatLT bw.val hbwlt = 9#19 by apply BitVec.eq_of_toNat_eq; simp [hb9]]; decide) (cb + 76#64) hE s gas φ μ hat aH J1
      (asm_at_off (by omega) aO) J2 (fun k hk => hxk k (by omega))
    exact ⟨n, hn0, hseg, h1, h2⟩
  · -- near: both jumps are one `B`
    rw [hn] at hj1 hj2 hbw hf2
    simp only [hn, ↓reduceIte] at hjl hxk
    have hlen : L.code.length ≤ 2 ^ 20 := by simpa [nearOf] using hn
    obtain ⟨b1, hJ1, hb1⟩ := jump_lnsym_near j1 f1 _ hj1
    obtain ⟨b2, hJ2, hb2⟩ := jump_lnsym_near j2 f2 _ hj2
    obtain ⟨aH, aJ1, aO, aJ2⟩ := pieces_asm s eC H j1 O j2 _ _ _ _ h hH hJ1 hO hJ2 hc'
    simp only [hH7, hO4, List.length_cons, List.length_nil] at aJ1 aO aJ2
    have d1 : (chargeCtxOf L i).cont.bv - f1.bv = eL - (eC + BitVec.ofNat 64 (4 * 7)) := by
      rw [hcont, hf1', show BitVec.ofNat 64 (4 * 7) = 28#64 from rfl]; bv_omega
    have d2 : (chargeCtxOf L i).stubs.exit.bv - f2.bv =
        (cb + 76#64) - (eC + BitVec.ofNat 64 (28 + 4 * 1 + 16)) := by
      have hat' : (chargeCtxOf L i).at.bv = eC - cb := rfl
      simp only [↓reduceIte] at hf2
      rw [hexit, hf2, hat', show BitVec.ofNat 64 (28 + 4 * 1 + 16) = 48#64 from rfl]
      bv_omega
    rw [d1] at hb1
    rw [d2] at hb2
    have hoffL : (eL - cb).toNat < L.code.length := hin.1
    have hoffL4 : (eL - cb).toNat % 4 = 0 := hin.2
    have hoffC2 : offC + 52 ≤ L.code.length := by rw [hcl, hjl] at hoffC; omega
    have r1 := near_range cb (BitVec.ofNat 64 (offC + 28)) (eL - cb)
      (by simp; omega) (by omega) (by simp; omega) hoffL4
    rw [show cb + (eL - cb) = eL by bv_omega,
      show cb + BitVec.ofNat 64 (offC + 28) = eC + BitVec.ofNat 64 (4 * 7) by
        rw [heC']; apply BitVec.eq_of_toNat_eq; simp; omega] at r1
    have r2 := near_range cb (BitVec.ofNat 64 (offC + 48)) 76#64
      (by simp; omega) (by decide) (by simp; omega) (by decide)
    rw [show cb + BitVec.ofNat 64 (offC + 48) = eC + BitVec.ofNat 64 (28 + 4 * 1 + 16) by
        rw [heC']; apply BitVec.eq_of_toNat_eq; simp; omega] at r2
    have J1 := near_jump_ok s _ _ b1 aJ1 hb1 r1.1 r1.2
    have J2 := near_jump_ok s (eC + BitVec.ofNat 64 (28 + 4 * 1 + 16)) (cb + 76#64) b2
      (asm_at_off (by omega) aJ2) hb2 r2.1 r2.2
    have hb3 : bw.val = 3 := hbw
    obtain ⟨n, hn0, hseg, h1, h2⟩ := Recomp.Arm64.Misc.charge_ok L i cost hcost hi 1
      (BitVec.ofNatLT bw.val hbwlt)
      (by rw [show BitVec.ofNatLT bw.val hbwlt = 3#19 by apply BitVec.eq_of_toNat_eq; simp [hb3]]; decide) (cb + 76#64) hE s gas φ μ hat aH J1
      (asm_at_off (by omega) aO) J2 (fun k hk => hxk k (by omega))
    exact ⟨n, hn0, hseg, h1, h2⟩


/-! ## Facts about the stub blob for the memory slow path (group 2b) -/

/-- **The stub blob is the stub group's stubs followed by the memory slow path.** -/
theorem stubs_split (L : RecompilerCore.Layout) :
    ∃ w, templates.mem.emit_slow (nearOf L) = ok w ∧
      arm64Backend.stubs L = wfBytes stubsWf ++ bytesOf w := by
  obtain ⟨n, hn, hnb⟩ := Refines.JamRecompArm64.mem_slow_len_ok
  obtain ⟨w, hw, hwl⟩ := Refines.JamRecompArm64.spec_eq_ok
    (Refines.JamRecompArm64.mem_slow_emit_len (nearOf L) n hn)
  obtain ⟨h0, hv⟩ := Misc.emit_stubs_eq (nearOf L)
  obtain ⟨r, hr, hrv⟩ := emit_stubs_loop_eq (alloc.vec.Vec.from Misc.stubsList h0) w 0#usize
    (by have h39 : (alloc.vec.Vec.from Misc.stubsList h0).length = 39 := rfl
        have hwl' : w.length = n.val := hwl
        simp only [Refines.JamRecompArm64.maxLen] at hnb
        rw [h39, hwl']; scalar_tac)
  have he : templates.emit_stubs (nearOf L) = ok r := by
    simp [templates.emit_stubs, hv, hw, hr]
  refine ⟨w, hw, ?_⟩
  simp only [arm64Backend, he, okOr_ok]
  rw [← bytesOf_eq (alloc.vec.Vec.from Misc.stubsList h0) stubsWf stubsWf_val]
  simp only [bytesOf, hrv, List.flatMap_append]
  rfl

theorem stubsWf_bytes_length : (wfBytes stubsWf).length = 156 := by
  rw [wfBytes_length, stubsWf_length]

theorem stubsConst_eq : stubsConst = ⟨64#u64, 76#u64, 156#u64, 0#u64⟩ := by
  simp only [stubsConst, stub_offsets_dispatch, okOr_ok]

/-- The memory slow path's branch side conditions (2b's `emit_slow_link`), for the real offsets:
    the panic stub is within `B.cond` range of slow-path byte 216, the exit stub within `B` range
    of byte 232. -/
theorem stub_offsets_slow_ranges (s : module.StubOffsets) (hs : templates.stub_offsets = ok s) :
    ((s.panic.bv - (s.mem_slow.bv + 216#64)).toNat % 4 = 0 ∧
      ((s.panic.bv - (s.mem_slow.bv + 216#64)).toNat + 2 ^ 20) % 2 ^ 64 < 2 ^ 21) ∧
    ((s.exit.bv - (s.mem_slow.bv + 232#64)).toNat % 4 = 0 ∧
      ((s.exit.bv - (s.mem_slow.bv + 232#64)).toNat + 2 ^ 27) % 2 ^ 64 < 2 ^ 28) := by
  rw [stub_offsets_dispatch] at hs
  obtain rfl := Result.ok_injective hs
  decide

/-- **The ARM64 backend meets `ChargeTemplateOK`**: the charge sequence is jam-lean's gas stage
    (`chargeGas` with ϱ̃ = ⊥), case for case. No hypotheses. -/
theorem chargeTemplateOK : RecompilerCore.ChargeTemplateOK target arm64Backend := by
  intro L i cost hcost hCH hst hx hd _ hi hin _ s gas φ μ hc _ hat
  exact chargeTemplateOK_of L i cost hcost hCH hst hx hd hi hin s gas φ μ hc hat

/-- **ARM64's `CodeSub`**: installed code contains every sub-range `CodeHas` names. -/
theorem codeSub : RecompilerCore.CodeSub target := by
  intro s L a bs hc hh
  obtain ⟨off, rfl, h4, hl, hle, hbs⟩ := hh
  exact codeAt_sub hc h4 hl hle hbs

/-! ## The memory slow path in the code (for group 2b) -/

theorem slow_codeHas (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L) :
    ∃ w, templates.mem.emit_slow (nearOf L) = ok w ∧
      L.CodeHas (L.codeBase + stubsConst.mem_slow.bv) (bytesOf w) := by
  obtain ⟨w, hw, hsplit⟩ := stubs_split L
  refine ⟨w, hw, ?_⟩
  have hge := stubs_length_ge L
  obtain ⟨off, hoff, h4, hl, hle, htake⟩ := hst
  have h0 : off = 0 := by
    have h1 : (BitVec.ofNat 64 off) = 0#64 := by
      have := congrArg (· - L.codeBase) hoff
      simpa using this.symm
    have h2 : off < 2 ^ 64 := by have := hx.1; omega
    have := congrArg BitVec.toNat h1
    simp at this; omega
  subst h0
  have hS := stubsWf_bytes_length
  rw [hsplit] at hl hle htake
  rw [List.drop_zero] at htake
  rw [List.length_append, hS] at hl hle htake
  refine ⟨156, ?_, by decide, by omega, by omega, ?_⟩
  · rw [stubsConst_eq]; rfl
  · have h2 := congrArg (List.drop 156) htake
    rw [List.drop_take, List.drop_left' hS] at h2
    simpa using h2

theorem slow_codeAt (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L)
    (s : ArmState) (hF : RecompilerCore.Fixed target L s) :
    ∃ w, templates.mem.emit_slow (nearOf L) = ok w ∧
      CodeAt s (L.codeBase + stubsConst.mem_slow.bv) (bytesOf w) := by
  obtain ⟨w, hw, hh⟩ := slow_codeHas L hst hx
  exact ⟨w, hw, codeSub s L _ _ hF.1 hh⟩

theorem slow_inCode (L : RecompilerCore.Layout)
    (hst : L.CodeHas L.codeBase (arm64Backend.stubs L)) (hx : RecompilerCore.ExitOutsideCode L)
    (w : alloc.vec.Vec encode.Inst) (hw : templates.mem.emit_slow (nearOf L) = ok w)
    (k : Nat) (hk : 4 * k < (bytesOf w).length) :
    L.InCode (L.codeBase + stubsConst.mem_slow.bv + BitVec.ofNat 64 (4 * k)) := by
  obtain ⟨w', hw', hh⟩ := slow_codeHas L hst hx
  rw [hw] at hw'; obtain rfl := Result.ok_injective hw'
  obtain ⟨off, hoff, h4, -, hle, -⟩ := hh
  have hxl := hx.1
  have e : L.codeBase + stubsConst.mem_slow.bv + BitVec.ofNat 64 (4 * k) - L.codeBase =
      BitVec.ofNat 64 (off + 4 * k) := by
    rw [hoff]; apply BitVec.eq_of_toNat_eq; simp; omega
  refine ⟨?_, ?_⟩ <;> rw [e] <;> simp <;> omega

end Recomp.Arm64.MiscRust
