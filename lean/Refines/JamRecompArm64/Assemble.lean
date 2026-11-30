import Refines.JamRecompArm64.Compile

/-! # Where each template and charge sequence lies in the code -/

namespace Refines.JamRecompArm64.Lay

open Aeneas Aeneas.Std Result WP jam_recomp_arm64 Bridge.Pvm Bridge.Recomp RecompilerCore

theorem flatMap_range_drop_take {α : Type} (f : Nat → List α) {j n : Nat} (hj : j < n) :
    ((((List.range n).flatMap f).drop ((List.range j).flatMap f).length).take (f j).length) =
      f j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = (j + 1) + k := ⟨n - (j + 1), by omega⟩
  rw [List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
    List.append_assoc, List.drop_left]
  simp

theorem flatMap_range_length {α : Type} (f : Nat → List α) (g : Nat → Nat)
    (hg : ∀ j, (f j).length = g j) (k : Nat) :
    ((List.range k).flatMap f).length = ((List.range k).map g).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, List.flatMap_append, ih, hg]

theorem offL_eq_sum (prog : jam_pvm.program.Program) (near : Bool) (S k : Nat) :
    offL prog near S k = S + ((List.range k).map (stepL prog near)).sum := by
  induction k with
  | zero => simp [offL]
  | succ k ih => simp [offL, List.range_succ, ih]; omega

theorem offC_eq_sum (prog : jam_pvm.program.Program) (T ch k : Nat) :
    offC prog T ch k = T +
      ((List.range k).map (fun j => if (programOf prog).vInst j then ch else 0)).sum := by
  induction k with
  | zero => simp [offC]
  | succ k ih => simp [offC, List.range_succ, ih]; omega


/-! ## Facts about the stubs -/

theorem stubsConst_eq : stubsConst = stubsR := by
  obtain ⟨_, _, s', _, _, hs', -⟩ := stub_offsets_dispatch
  rw [stubsR, stubsConst, hs', okOr_ok, okOr_ok]

theorem stubsR_facts : stubsR.call.val = 0 ∧ stubsR.panic.val % 4 = 0 ∧
    stubsR.panic.val < tStart ∧ 4 ≤ tStart ∧ tStart % 4 = 0 ∧ tStart ≤ 8 * maxLen := by
  obtain ⟨s, a, s', hs, ha, hs', hp, -, hc, -⟩ := stub_offsets_dispatch
  obtain ⟨n, a', b, ha', hb, hsl, hnv, hab, hbb⟩ := stubs_len_dispatch
  rw [ha] at ha'; obtain rfl := Result.ok_injective ha'
  obtain ⟨hc0, hpl, hp4, -, -⟩ := stub_offsets_in_range s a hs ha
  have hsr : stubsR = s' := by rw [stubsR, hs', okOr_ok]
  have hts : tStart = 4 * n.val := by simp [tStart, hsl, okOr_ok]
  have hapos : 1 ≤ a.val := by omega
  rw [hsr, hts, hp, hc]
  refine ⟨hc0, hp4, by omega, by omega, by omega, by simp only [maxLen] at *; omega⟩

theorem emit_stubs_len (near : Bool) :
    4 * (okOr (templates.emit_stubs near) emptyVec).val.length = tStart := by
  obtain ⟨xs, hxs, a, b, ha, hb, hx, -, -⟩ := spec_eq_ok (emit_stubs_spec near)
  obtain ⟨n, a', b', ha', hb', hsl, hnv, -, -⟩ := stubs_len_dispatch
  obtain ⟨m, hm, -⟩ := stubs_len_ok
  obtain ⟨k, hk, -⟩ := mem_slow_len_ok
  have hal := spec_eq_ok (stubs_emit_len near m hm)
  have hbl := spec_eq_ok (mem_slow_emit_len near k hk)
  obtain ⟨a2, ha2, hal2⟩ := hal; obtain ⟨b2, hb2, hbl2⟩ := hbl
  rw [ha] at ha2; obtain rfl := Result.ok_injective ha2
  rw [hb] at hb2; obtain rfl := Result.ok_injective hb2
  rw [hm] at ha'; obtain rfl := Result.ok_injective ha'
  rw [hk] at hb'; obtain rfl := Result.ok_injective hb'
  simp [tStart, hsl, okOr_ok, hxs, hx, hal2, hbl2, hnv]

theorem bytesOf_length (xs : alloc.vec.Vec encode.Inst) : (bytesOf xs).length = 4 * xs.val.length := by
  rw [bytesOf_eq, listBytes_length]

theorem abs_sub (b : Bases) (x : Nat) (hx : x < 2 ^ 64) : (abs b x - b.codeBase).toNat = x := by
  simp [abs]; omega


/-! ## The stubs-only module -/

theorem panicStub_eq (b : Bases) (m : ModuleL) (hm : m.stubs.panic = stubsR.panic.val) :
    arm64Backend.panicStub (place m b) = abs b m.stubs.panic := by
  simp only [arm64Backend, place, abs, hm, stubsConst_eq]
  congr 1
  rw [show stubsR.panic.val = stubsR.panic.bv.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem layoutSpec_stubs_only (p : ByteArray) (m : module.Module) (b : Bases)
    (hnone : ∀ P, PVM.Blob.parse? p = some P → P.vBlob = false)
    (hcode : m.code.val.map (·.bv) = bytesOf (okOr (templates.emit_stubs true) emptyVec))
    (hl : m.entry_l.val = []) (hc : m.entry_c.val = []) (hd : m.djump.val = [])
    (hs : m.stubs = stubsR) (hb : BasesOK (moduleOf m) b) :
    LayoutSpec (place (moduleOf m) b) arm64Backend p := by
  obtain ⟨hcall, -, -, h4, -, hts⟩ := stubsR_facts
  have hlen : (moduleOf m).code.length = tStart := by
    simp only [moduleOf]; rw [hcode, bytesOf_length, emit_stubs_len]
  have hnear : nearOf (place (moduleOf m) b) = true := by
    unfold nearOf; apply decide_eq_true
    show (moduleOf m).code.length ≤ 2 ^ 20
    rw [hlen]; simp only [maxLen] at hts; omega
  have hdeb : ∀ i, PVM.deblob p i = none := by
    intro i; unfold PVM.deblob
    cases h : PVM.Blob.parse? p with
    | none => rfl
    | some P => simp [hnone P h]
  have hpan : (moduleOf m).stubs.panic = stubsR.panic.val := by simp [moduleOf, stubsOf, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hb.2.1, hb.1⟩
  · -- the stubs are at the start of the code
    have hst : arm64Backend.stubs (place (moduleOf m) b) =
        bytesOf (okOr (templates.emit_stubs true) emptyVec) := by
      show bytesOf (okOr (templates.emit_stubs (nearOf _)) emptyVec) = _; rw [hnear]
    have hpc : (place (moduleOf m) b).code = bytesOf (okOr (templates.emit_stubs true) emptyVec) := by
      simp [place, moduleOf, hcode]
    refine ⟨0, by simp [arm64Backend, place], rfl, by rw [hst, bytesOf_length]; omega, ?_, ?_⟩ <;>
      rw [hst, hpc] <;> simp
  · -- 4-aligned code address
    simp only [Layout.InCode, arm64Backend, place, BitVec.sub_self, BitVec.toNat_zero]
    refine ⟨?_, by simp⟩; rw [hlen]; omega
  · simp [place, arm64Backend, abs, moduleOf, stubsOf, hs, hcall]
  · intro i _
    have hpd := panicStub_eq b (moduleOf m) hpan
    have hE : (place (moduleOf m) b).entryL i = abs b (moduleOf m).stubs.panic := by
      simp [place, moduleOf, hl]
    have hC : (place (moduleOf m) b).entryC i = abs b (moduleOf m).stubs.panic := by
      simp [place, moduleOf, hc]
    exact ⟨by rw [hE, hpd], by rw [hC, hpd]⟩
  · intro i P h; rw [hdeb i] at h; cases h
  · intro P hP hv; rw [hnone P hP] at hv; cases hv
  · intro i j P Q h; rw [hdeb i] at h; cases h

end Refines.JamRecompArm64.Lay
