import RecompArm64.Templates.MiscCharge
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
  obtain ⟨off, hoff, hle, htake⟩ := hst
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

end Recomp.Arm64.MiscRust
