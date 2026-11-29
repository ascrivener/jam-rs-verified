import Refines.JamAssurances.Basic
import Refines.JamEd25519
import Refines.JamHash.Blake2b

/-! # Assurances (`crates/jam-assurances`): the transition

`assurances_spec`: the Rust `assurances` returns jam-lean's `JAM.assurances` under the bridges. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAssurances

open jam_assurances Bridge Refines.JamCodec

/-- Every assurance from index `j` checked in turn: `Spec.Assurances.checkAll`. -/
theorem check_all_loop_spec {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs)
    (einst : jam_ed25519.EdVerify E) (hH : HashRefines hinst.hash256) (c : JAM.Crypto)
    (hE : EdVerifyRefines einst.ed_verify c) (i : AssurancesInput)
    (rho : Slice (Option jam_codec.AvailAssignment)) (xs : Slice jam_codec.Assurance)
    (prev : Option U16) (j : Usize) (hj : j.val ≤ xs.length) :
    check_all_loop hinst einst i rho xs prev j ⦃ r => unitResult r =
      Spec.Assurances.checkAll c (assurancesInput i) (availAssignments rho.val) (prev.map (·.val))
        ((xs.val.drop j.val).map assurance) ⦄ := by
  unfold check_all_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    have hd : xs.val.drop j.val = a :: xs.val.drop (j.val + 1) := by
      rw [ha]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hd, List.map_cons, Spec.Assurances.checkAll]
    step with check_assurance_spec hinst einst hH c hE i rho prev a as ⟨r, hr⟩
    rw [← hr]
    rcases r with _ | e
    · simp only [unitResult]
      step as ⟨j1, hj1⟩
      step with check_all_loop_spec hinst einst hH c hE i rho xs (some a.assurer) j1 (by scalar_tac)
        as ⟨r2, hr2⟩
      show unitResult r2 = _
      rw [hr2, hj1]; rfl
    · simp only [unitResult, WP.spec_ok]
  · rename_i hge
    have : xs.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, Spec.Assurances.checkAll, unitResult]
termination_by xs.length - j.val
decreasing_by scalar_decr_tac

/-- The number of jam-lean assurances with bit `c` set. -/
def countBit (xs : List JAM.Assurance) (c : Nat) : Nat := (xs.filter fun a => a.bitfield.getD c false).length

theorem countBit_cons (x : JAM.Assurance) (l : List JAM.Assurance) (c : Nat) :
    countBit (x :: l) c = (if x.bitfield.getD c false then 1 else 0) + countBit l c := by
  unfold countBit; rw [List.filter_cons]; split <;> simp; omega

theorem count_loop_spec (xs : Slice jam_codec.Assurance) (c : Usize) (n : Usize) (j : Usize)
    (hj : j.val ≤ xs.length) (hn : n.val ≤ j.val) :
    count_loop xs c n j ⦃ r => r.val = n.val + countBit ((xs.val.drop j.val).map assurance) c.val ⦄ := by
  unfold count_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : j.val < xs.length := by scalar_tac
    step as ⟨a, ha⟩
    have hd : xs.val.drop j.val = a :: xs.val.drop (j.val + 1) := by
      rw [ha]; exact List.drop_eq_getElem_cons (by scalar_tac)
    unfold assured
    step as ⟨b, hb⟩
    have hbv : (assurance a).bitfield.getD c.val false = b := by
      rw [hb]; simp [assurance, alloc.vec.Vec.deref]
    rw [hd, List.map_cons]
    by_cases h : b = true
    · simp only [h, ↓reduceIte]
      step as ⟨n1, hn1⟩
      step as ⟨j1, hj1⟩
      step with count_loop_spec xs c n1 j1 (by rw [hj1]; omega) (by rw [hj1, hn1]; omega) as ⟨r, hr⟩
      rw [hr, hn1, hj1, countBit_cons, hbv, if_pos h]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      step as ⟨j1, hj1⟩
      step with count_loop_spec xs c n j1 (by rw [hj1]; omega) (by rw [hj1]; omega) as ⟨r, hr⟩
      rw [hr, hj1, countBit_cons, hbv, if_neg h]; omega
  · rename_i hge
    have : xs.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, countBit]
termination_by xs.length - j.val
decreasing_by all_goals (have h1 : ((1#usize : Usize).val) = 1 := rfl; omega)

theorem two_thirds_spec (v : Usize) : two_thirds v ⦃ r => r.val = 2 * v.val / 3 ⦄ := by
  unfold two_thirds
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi3 : (if i2 = 0#usize then ok 0#usize else ok 1#usize) ⦃ i3 =>
      i3.val = if v.val % 3 = 0 then 0 else 1 ⦄ := by
    split
    · rename_i h; have : i2.val = 0 := by rw [h]; rfl
      have h0 : v.val % 3 = 0 := by omega
      simp only [WP.spec_ok, h0, ↓reduceIte]; rfl
    · rename_i h; have : i2.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
      have h0 : v.val % 3 ≠ 0 := by omega
      simp only [WP.spec_ok, h0, ↓reduceIte]; rfl
  apply Aeneas.Std.WP.spec_bind hi3
  intro i3 hi3v
  have : i3.val ≤ i1.val := by rw [hi3v, hi1, hi]; split <;> omega
  step as ⟨r, hr⟩
  rw [hr, hi1, hi3v, hi]; split <;> omega

/-- Core `c` is assured by more than two thirds of the validators: $3 n > 2 v$. -/
theorem available_spec (xs : Slice jam_codec.Assurance) (c v : Usize) :
    available xs c v ⦃ b => b = decide (3 * countBit (xs.val.map assurance) c.val > 2 * v.val) ⦄ := by
  unfold available count
  step with count_loop_spec xs c 0#usize 0#usize (by simp) (by simp) as ⟨n, hn⟩
  step with two_thirds_spec v as ⟨t, ht⟩
  apply decide_eq_decide.mpr
  show t.val < n.val ↔ _
  rw [hn, ht]; simp only [List.drop_zero, Nat.zero_add]; omega

theorem encoding_spec (r : jam_codec.WorkReport) (hs : ReportSorted r)
    (hf : (workReport r).encode.length ≤ Usize.max) :
    encoding r ⦃ v => bytes v = (workReport r).encode ⦄ := by
  unfold encoding
  step with workReport_encode_refines r hs.1 hs.2 (alloc.vec.Vec.new U8) (by simpa using hf)
    as ⟨v, hv⟩
  simpa using hv

theorem bytes_eq_loop_spec (a b : Slice U8) (i : Usize) (hl : a.length = b.length) (hi : i.val ≤ a.length) :
    bytes_eq_loop a b i ⦃ r => r = decide (a.val.drop i.val = b.val.drop i.val) ⦄ := by
  unfold bytes_eq_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : i.val < a.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hda : a.val.drop i.val = x :: a.val.drop (i.val + 1) := by
      rw [hx]; exact List.drop_eq_getElem_cons (by scalar_tac)
    have hdb : b.val.drop i.val = y :: b.val.drop (i.val + 1) := by
      rw [hy]; exact List.drop_eq_getElem_cons (by scalar_tac)
    rw [hda, hdb]
    split
    · rename_i hne
      simp only [WP.spec_ok]
      have : x ≠ y := by simpa using hne
      simp [this]
    · rename_i heq
      have : x = y := UScalar.eq_of_val_eq (by simpa using heq)
      step as ⟨i4, hi4⟩
      step with bytes_eq_loop_spec a b i4 hl (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hi4, this]; simp
  · rename_i hge
    have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [h1, h2]
termination_by a.length - i.val
decreasing_by scalar_decr_tac

theorem bytes_eq_spec (a b : Slice U8) : bytes_eq a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold bytes_eq
  dsimp only
  split
  · rename_i hne
    simp only [WP.spec_ok]
    have : a.val.length ≠ b.val.length := by
      intro h
      have : a.len = b.len := UScalar.eq_of_val_eq (by simpa using h)
      simp [this] at hne
    have : a.val ≠ b.val := fun h => this (by rw [h])
    simp [this]
  · rename_i heq
    have hl : a.length = b.length := by
      simp only [bne_iff_ne, ne_eq, not_not] at heq; have := congrArg UScalar.val heq; simpa using this
    step with bytes_eq_loop_spec a b 0#usize hl (by simp) as ⟨r, hr⟩
    simpa using hr

theorem contains_bytes_loop_spec (es : Slice (alloc.vec.Vec U8)) (e : Slice U8) (j : Usize)
    (hj : j.val ≤ es.length) :
    contains_bytes_loop es e j ⦃ r => r = (es.val.drop j.val).any (fun v => decide (v.val = e.val)) ⦄ := by
  unfold contains_bytes_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : j.val < es.length := by scalar_tac
    step as ⟨v, hv⟩
    have hd : es.val.drop j.val = v :: es.val.drop (j.val + 1) := by
      rw [hv]; exact List.drop_eq_getElem_cons (by scalar_tac)
    have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
    step with bytes_eq_spec (alloc.vec.Vec.deref v) e as ⟨b, hb⟩
    rw [hdv] at hb
    rw [hd, List.any_cons]
    split
    · rename_i h; simp only [WP.spec_ok]; rw [h] at hb; simp [← hb]
    · rename_i h
      have : b = false := by simpa using h
      step as ⟨j1, hj1⟩
      step with contains_bytes_loop_spec es e j1 (by scalar_tac) as ⟨r, hr⟩
      rw [hr, hj1, ← hb, this]; simp
  · rename_i hge
    have : es.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this]
termination_by es.length - j.val
decreasing_by scalar_decr_tac

/-- Core `c`'s contribution to $\mathbf{R}$ (jam-lean `availableReports`). -/
def availF (xs : List JAM.Assurance) (v : Nat) (ρ : JAM.AvailAssignments) (c : Nat) :
    Option JAM.WorkReport :=
  if 3 * countBit xs c > 2 * v then (ρ.getD c none).map (·.guarantee.report) else none

theorem availableReports_eq (i : JAM.AssurancesInput) (ρ : JAM.AvailAssignments) (xs : List JAM.Assurance) :
    Spec.Assurances.availableReports i ρ xs =
      (List.range ρ.length).filterMap (availF xs i.activeEd.length ρ) := rfl

theorem getD_availAssignments (ρ : List (Option jam_codec.AvailAssignment)) (c : Nat) :
    (availAssignments ρ).getD c none = (ρ.getD c none).map availAssignment := by
  unfold availAssignments
  by_cases h : c < ρ.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; rfl

theorem available_encodings_loop_spec (rho : Slice (Option jam_codec.AvailAssignment))
    (xs : Slice jam_codec.Assurance) (v : Usize) (es : alloc.vec.Vec (alloc.vec.Vec U8)) (c : Usize)
    (hc : c.val ≤ rho.length) (hes : es.val.length ≤ c.val) (hinv : RhoInv rho.val) :
    available_encodings_loop rho xs v es c ⦃ es' => es'.val.map bytes = es.val.map bytes ++
      ((List.range' c.val (rho.length - c.val)).filterMap
        (availF (xs.val.map assurance) v.val (availAssignments rho.val))).map JAM.WorkReport.encode ⦄ := by
  unfold available_encodings_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : c.val < rho.length := by scalar_tac
    have hk : rho.length - c.val = (rho.length - (c.val + 1)) + 1 := by omega
    step with available_spec xs c v as ⟨b, hb⟩
    have hes1 : (if b then do
          let o ← Slice.index_usize rho c
          match o with
          | none => ok es
          | some p => do
            let w ← encoding p.guarantee.report
            alloc.vec.Vec.push es w
        else ok es) ⦃ es1 => es1.val.length ≤ c.val + 1 ∧ es1.val.map bytes = es.val.map bytes ++
          ((availF (xs.val.map assurance) v.val (availAssignments rho.val) c.val).map
            JAM.WorkReport.encode).toList ⦄ := by
      split
      · rename_i hbt
        have hcond : 3 * countBit (xs.val.map assurance) c.val > 2 * v.val := by
          rw [hb] at hbt; simpa using hbt
        step as ⟨o, ho⟩
        have hgo : (availAssignments rho.val).getD c.val none = o.map availAssignment := by
          rw [getD_availAssignments, List.getD_eq_getElem _ _ (by scalar_tac), ho]
        rcases o with _ | p
        · simp only [WP.spec_ok]
          refine ⟨by omega, ?_⟩
          simp only [availF, hcond, ↓reduceIte, hgo]; simp
        · have hpm : some p ∈ rho.val := by rw [ho]; exact List.getElem_mem _
          obtain ⟨hs, hf⟩ := hinv _ hpm p rfl
          step with encoding_spec p.guarantee.report hs hf as ⟨w, hw⟩
          step as ⟨es1, hes1⟩
          constructor
          · rw [hes1]; simp; omega
          · rw [hes1]
            simp only [availF, hcond, ↓reduceIte, hgo, List.map_append, List.map_cons, List.map_nil, hw]
            rfl
      · rename_i hbf
        have hcond : ¬ 3 * countBit (xs.val.map assurance) c.val > 2 * v.val := by
          rw [hb] at hbf; simpa using hbf
        simp only [WP.spec_ok]
        refine ⟨by omega, ?_⟩
        simp [availF, hcond]
    apply Aeneas.Std.WP.spec_bind hes1
    intro es1 ⟨hl1, hv1⟩
    step as ⟨c1, hc1⟩
    step with available_encodings_loop_spec rho xs v es1 c1 (by scalar_tac) (by rw [hc1]; omega) hinv
      as ⟨es2, hes2⟩
    rw [hes2, hv1, hk, List.range'_succ, List.filterMap_cons, hc1]
    cases availF (xs.val.map assurance) v.val (availAssignments rho.val) c.val <;> simp
  · rename_i hge
    have : rho.length - c.val = 0 := by scalar_tac
    simp [this]
termination_by rho.length - c.val
decreasing_by scalar_decr_tac

/-- Core `c`'s entry of $\rho$ after assurances (jam-lean `postRho`). -/
def postF (params : JAM.Params) (i : JAM.AssurancesInput) (ρ : JAM.AvailAssignments)
    (R : List JAM.WorkReport) (c : Nat) : Option JAM.AvailAssignment :=
  match ρ.getD c none with
  | none => none
  | some p =>
    if R.any (·.encode == p.guarantee.report.encode) || i.slot ≥ p.time + params.assuranceTimeout ||
        i.activeEd.length ≠ i.postActiveCount then none
    else some p

theorem postRho_eq (params : JAM.Params) (i : JAM.AssurancesInput) (ρ : JAM.AvailAssignments)
    (R : List JAM.WorkReport) :
    Spec.Assurances.postRho params i ρ R = (List.range ρ.length).map (postF params i ρ R) := rfl

theorem availF_mem (xs : List JAM.Assurance) (v : Nat) (ρ : JAM.AvailAssignments) (n c : Nat)
    (hc : c < n) (x : JAM.WorkReport) (h : availF xs v ρ c = some x) :
    x ∈ (List.range n).filterMap (availF xs v ρ) :=
  List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, h⟩

theorem drop_set_succ {α : Type} (l : List α) (c : Nat) (x : α) :
    (l.set c x).drop (c + 1) = l.drop (c + 1) := by
  induction l generalizing c with
  | nil => simp
  | cons y l ih => cases c <;> simp [ih]

theorem assurances_loop_spec (params : JAM.Params) (ji : JAM.AssurancesInput)
    (timeout slot : U32) (xs : Slice jam_codec.Assurance) (v : Usize)
    (es : alloc.vec.Vec (alloc.vec.Vec U8)) (changed : Bool)
    (rho0 : List (Option jam_codec.AvailAssignment)) (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (r : alloc.vec.Vec jam_codec.WorkReport) (out : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (c : Usize)
    (hto : timeout.val = params.assuranceTimeout) (hslot : slot.val = ji.slot)
    (hv : v.val = ji.activeEd.length)
    (hch : changed = decide (ji.activeEd.length ≠ ji.postActiveCount)) (hinv : RhoInv rho0)
    (hlen : rho.val.length = rho0.length) (hdrop : rho.val.drop c.val = rho0.drop c.val)
    (hc : c.val ≤ rho0.length)
    (hes : es.val.map bytes = (Spec.Assurances.availableReports ji (availAssignments rho0)
      (xs.val.map assurance)).map JAM.WorkReport.encode)
    (hr : r.val.map workReport = (List.range c.val).filterMap
      (availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0)))
    (hout : availAssignments out.val = (List.range c.val).map (postF params ji (availAssignments rho0)
      (Spec.Assurances.availableReports ji (availAssignments rho0) (xs.val.map assurance))))
    (hrl : r.val.length ≤ c.val) (hol : out.val.length = c.val) :
    assurances_loop timeout slot xs v es changed rho r out c ⦃ res =>
      res.1.val.map workReport = Spec.Assurances.availableReports ji (availAssignments rho0)
        (xs.val.map assurance) ∧
      availAssignments res.2.val = Spec.Assurances.postRho params ji (availAssignments rho0)
        (Spec.Assurances.availableReports ji (availAssignments rho0) (xs.val.map assurance)) ⦄ := by
  unfold assurances_loop
  dsimp only
  generalize hR : Spec.Assurances.availableReports ji (availAssignments rho0) (xs.val.map assurance) = R
    at hes hout ⊢
  have hn : (availAssignments rho0).length = rho0.length := by simp [availAssignments]
  split
  · rename_i hlt
    have hlt' : c.val < rho0.length := by rw [← hlen]; scalar_tac
    have hk : (List.range (c.val + 1)) = List.range c.val ++ [c.val] := List.range_succ
    have hrc : rho.val[c.val]'(by omega) = rho0[c.val] := by
      have h1 := congrArg (fun l => l[0]?) hdrop
      simp only [List.getElem?_drop, Nat.add_zero] at h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt'] at h1
      simpa using h1
    have hgo : (availAssignments rho0).getD c.val none = rho0[c.val].map availAssignment := by
      rw [getD_availAssignments, List.getD_eq_getElem _ _ hlt']
    step as ⟨o, back, ho, hback⟩
    rw [hrc] at ho
    have hRdef : R = (List.range rho0.length).filterMap
        (availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0)) := by
      rw [← hR, availableReports_eq, hn]
    have hstep : (match o with
        | none => do
          let out2 ← out.push none
          ok (back none, r, out2)
        | some p => do
          let b ← available xs c v
          if b = true then do
              let r2 ← r.push p.guarantee.report
              let out2 ← out.push none
              ok (back none, r2, out2)
            else do
              let w ← encoding p.guarantee.report
              let b1 ← contains_bytes es.deref w.deref
              let (v1, v2) ←
                if b1 = true then do
                    let out2 ← out.push none
                    ok (back none, out2)
                  else do
                    let i2 ← lift (UScalar.cast UScalarTy.U64 slot)
                    let i3 ← lift (UScalar.cast UScalarTy.U64 p.time)
                    let i4 ← lift (UScalar.cast UScalarTy.U64 timeout)
                    let i5 ← i3 + i4
                    if i2 ≥ i5 then do
                        let out2 ← out.push none
                        ok (back none, out2)
                      else
                        if changed = true then do
                          let out2 ← out.push none
                          ok (back none, out2)
                        else do
                          let out2 ← out.push o
                          ok (back none, out2)
              ok (v1, r, v2)) ⦃ t =>
        t.1 = back none ∧
        t.2.1.val.map workReport = r.val.map workReport ++
          (availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0) c.val).toList ∧
        t.2.1.val.length ≤ c.val + 1 ∧
        availAssignments t.2.2.val = availAssignments out.val ++
          [postF params ji (availAssignments rho0) R c.val] ∧
        t.2.2.val.length = c.val + 1 ⦄ := by
      have hpush : out.val.length < Usize.max := by have := hlen; scalar_tac
      rcases o with _ | p
      · have hf : availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0) c.val = none := by
          unfold availF; rw [hgo, ← ho]; simp
        have hp : postF params ji (availAssignments rho0) R c.val = none := by
          unfold postF; rw [hgo, ← ho]; rfl
        step as ⟨out2, hout2⟩
        and_intros
        all_goals first
          | rfl | omega | (simp [hf]; done) | (simp [hout2, hol]; done)
          | (rw [hp, hout2]; simp [availAssignments]; done)
      · have hpm : some p ∈ rho0 := by rw [ho]; exact List.getElem_mem _
        obtain ⟨hs, hfit⟩ := hinv _ hpm p rfl
        have hgo' : (availAssignments rho0).getD c.val none = some (availAssignment p) := by
          rw [hgo, ← ho]; rfl
        step with available_spec xs c v as ⟨b, hb⟩
        rw [hv] at hb
        split
        · rename_i hbt
          have hcond : 3 * countBit (xs.val.map assurance) c.val > 2 * ji.activeEd.length := by
            rw [hb] at hbt; simpa using hbt
          have hf : availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0) c.val =
              some (workReport p.guarantee.report) := by
            unfold availF; rw [hgo']; simp [hcond, availAssignment, guarantee]
          have hin : workReport p.guarantee.report ∈ R := by
            rw [hRdef]; exact availF_mem _ _ _ _ _ hlt' _ hf
          have hp : postF params ji (availAssignments rho0) R c.val = none := by
            unfold postF; rw [hgo']
            have : R.any (·.encode == (availAssignment p).guarantee.report.encode) = true :=
              List.any_eq_true.mpr ⟨_, hin, by simp [availAssignment, guarantee]⟩
            simp [this]
          have hrpush : r.val.length < Usize.max := by have := hlen; scalar_tac
          step as ⟨r2, hr2⟩
          step as ⟨out2, hout2⟩
          and_intros
          all_goals first
            | rfl | omega | (simp [hf, hr2]; done) | (simp [hr2]; omega)
            | (rw [hp, hout2]; simp [availAssignments]; done) | (simp [hout2, hol]; done)
        · rename_i hbf
          have hcond : ¬ 3 * countBit (xs.val.map assurance) c.val > 2 * ji.activeEd.length := by
            rw [hb] at hbf; simpa using hbf
          have hf : availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0) c.val = none := by
            unfold availF; simp [hcond]
          step with encoding_spec p.guarantee.report hs hfit as ⟨w, hw⟩
          step with contains_bytes_loop_spec (alloc.vec.Vec.deref es) (alloc.vec.Vec.deref w) 0#usize
            (by simp) as ⟨b1, hb1⟩
          have hb1' : b1 = R.any (·.encode == (availAssignment p).guarantee.report.encode) := by
            rw [hb1]
            have hd1 : (alloc.vec.Vec.deref es).val = es.val := by simp [alloc.vec.Vec.deref]
            have hd2 : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
            rw [hd1, hd2, List.drop_zero]
            have e1 : es.val.any (fun u => decide (u.val = w.val)) =
                (es.val.map bytes).any (fun x => x == bytes w) := by
              rw [List.any_map]; congr 1; funext u
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, Function.comp, beq_iff_eq, bytes_def]
              exact (map_ofNat_inj u.val w.val).symm
            rw [e1, hes, List.any_map, hw]
            rfl
          have hpe : postF params ji (availAssignments rho0) R c.val =
              if b1 || ji.slot ≥ p.time.val + params.assuranceTimeout ||
                  ji.activeEd.length ≠ ji.postActiveCount then none else some (availAssignment p) := by
            unfold postF; rw [hgo', hb1']; rfl
          have fin : ∀ (x : Option jam_codec.AvailAssignment) (out2 : alloc.vec.Vec (Option jam_codec.AvailAssignment)),
              out2.val = out.val ++ [x] → x.map availAssignment = postF params ji (availAssignments rho0) R c.val →
              (r.val.map workReport = r.val.map workReport ++
                (availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0) c.val).toList ∧
              r.val.length ≤ c.val + 1 ∧
              availAssignments out2.val = availAssignments out.val ++
                [postF params ji (availAssignments rho0) R c.val] ∧
              out2.val.length = c.val + 1) := by
            intro x out2 h1 h2
            refine ⟨by simp [hf], by omega, by rw [h1, ← h2]; simp [availAssignments], by simp [h1, hol]⟩
          split
          · rename_i hb1t
            have hp : postF params ji (availAssignments rho0) R c.val = none := by rw [hpe, hb1t]; simp
            step as ⟨out2, hout2⟩
            exact fin none out2 hout2 hp.symm
          · rename_i hb1f
            have hb1f' : b1 = false := by simpa using hb1f
            step as ⟨i2, hi2⟩
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            have hi2v : i2.val = ji.slot := by rw [hi2, ← hslot]; simp
            have hi3v : i3.val = p.time.val := by rw [hi3]; simp
            have hi4v : i4.val = params.assuranceTimeout := by rw [hi4, ← hto]; simp
            have h32a : p.time.val < 2 ^ 32 := p.time.hBounds
            have h32b : timeout.val < 2 ^ 32 := timeout.hBounds
            have : i3.val + i4.val ≤ U64.max := by
              rw [hi3v, hi4v, ← hto, U64.max_eq]; omega
            step as ⟨i5, hi5⟩
            split
            · rename_i hge
              have hge' : ji.slot ≥ p.time.val + params.assuranceTimeout := by
                rw [← hi2v, ← hi3v, ← hi4v, ← hi5]; exact hge
              have hp : postF params ji (availAssignments rho0) R c.val = none := by
                rw [hpe, hb1f']; simp [hge']
              step as ⟨out2, hout2⟩
              exact fin none out2 hout2 hp.symm
            · rename_i hlt2
              have hlt2' : ¬ ji.slot ≥ p.time.val + params.assuranceTimeout := by
                rw [← hi2v, ← hi3v, ← hi4v, ← hi5]; exact hlt2
              split
              · rename_i hct
                have hne : ji.activeEd.length ≠ ji.postActiveCount := by rw [hch] at hct; simpa using hct
                have hp : postF params ji (availAssignments rho0) R c.val = none := by
                  rw [hpe, hb1f']; simp [hlt2', hne]
                step as ⟨out2, hout2⟩
                exact fin none out2 hout2 hp.symm
              · rename_i hcf
                have heq : ji.activeEd.length = ji.postActiveCount := by rw [hch] at hcf; simpa using hcf
                have hp : postF params ji (availAssignments rho0) R c.val = some (availAssignment p) := by
                  rw [hpe, hb1f']; simp [hlt2', heq]
                step as ⟨out2, hout2⟩
                exact fin (some p) out2 hout2 (by rw [hp]; rfl)
    apply Aeneas.Std.WP.spec_bind hstep
    rintro ⟨rho1, r1, out1⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    step as ⟨c1, hc1⟩
    have hrho1 : rho1.val = rho.val.set c.val none := by rw [h1, hback]; simp
    step with assurances_loop_spec params ji timeout slot xs v es changed rho0 rho1 r1 out1 c1
      hto hslot hv hch hinv (by rw [hrho1]; simpa using hlen)
      (by
        rw [hrho1, hc1, drop_set_succ]
        have := congrArg (List.drop 1) hdrop
        simpa [List.drop_drop, Nat.add_comm] using this)
      (by rw [hc1]; omega) (by rw [hR]; exact hes)
      (by rw [h2, hr, hc1, List.range_succ, List.filterMap_append]
          rcases hh : availF (xs.val.map assurance) ji.activeEd.length (availAssignments rho0) c.val
            with _ | x <;> simp [hh])
      (by rw [hR, h4, hout, hc1, List.range_succ, List.map_append]; rfl)
      (by rw [hc1]; omega) (by rw [hc1]; omega) as ⟨res, hres1, hres2⟩
    rw [hR] at hres1 hres2
    exact ⟨hres1, hres2⟩
  · rename_i hge
    have hcn : c.val = rho0.length := by have := hlen; scalar_tac
    simp only [WP.spec_ok]
    rw [hcn] at hr hout
    rw [hr, hout, postRho_eq, hn, ← hR, availableReports_eq, hn]
    exact ⟨rfl, rfl⟩
termination_by rho0.length - c.val
decreasing_by scalar_decr_tac

/-- **The assurances transition** (GP v0.8.1 §11.2): for a Blake2b instance satisfying
    `HashRefines`, an Ed25519 instance satisfying `EdVerifyRefines` for the crypto `c`, the timeout
    $\mathsf{U}$ of `params`, and a $\rho$ satisfying `RhoInv`, the Rust `assurances` returns, without
    panicking, jam-lean's `JAM.assurances params c` of the bridged inputs: the same error (in
    jam-lean's check order) or the same $\mathbf{R}$ and $\rho'$. -/
theorem assurances_spec {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs) (einst : jam_ed25519.EdVerify E)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (params : JAM.Params) (timeout : U32) (htimeout : timeout.val = params.assuranceTimeout)
    (i : AssurancesInput) (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (xs : Slice jam_codec.Assurance) (hρ : RhoInv rho.val) :
    assurances hinst einst timeout i rho xs ⦃ r => assurancesResult r =
      JAM.assurances params c (assurancesInput i) (availAssignments rho.val) (xs.val.map assurance) ⦄ := by
  unfold assurances
  rw [Spec.Assurances.assurances_eq]
  have hd : (alloc.vec.Vec.deref rho).val = rho.val := by simp [alloc.vec.Vec.deref]
  step with check_all_loop_spec hinst einst hH c hE i (alloc.vec.Vec.deref rho) xs none 0#usize (by simp)
    as ⟨r, hr⟩
  rw [hd] at hr
  simp only [Option.map_none, List.drop_zero] at hr
  rw [← hr]
  rcases r with _ | e
  · simp only [unitResult]
    have hv : (alloc.vec.Vec.len i.active_ed).val = (assurancesInput i).activeEd.length := by
      simp [assurancesInput]
    step with available_encodings_loop_spec (alloc.vec.Vec.deref rho) xs (alloc.vec.Vec.len i.active_ed)
      (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by rw [hd]; exact hρ) as ⟨es, hes⟩
    rw [hd] at hes
    step as ⟨i1, hi1⟩
    have hch : (alloc.vec.Vec.len i.active_ed != i1) =
        decide ((assurancesInput i).activeEd.length ≠ (assurancesInput i).postActiveCount) := by
      have hi1v : i1.val = i.post_active_count.val := by rw [hi1]; simp
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      rw [← hv]
      constructor
      · intro h1 h2; apply h1; apply UScalar.eq_of_val_eq; rw [h2, hi1v]; simp [assurancesInput]
      · intro h1 h2; apply h1; rw [h2, hi1v]; simp [assurancesInput]
    step with assurances_loop_spec params (assurancesInput i) timeout i.slot xs
      (alloc.vec.Vec.len i.active_ed) es _ rho.val rho (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      htimeout (by simp [assurancesInput]) hv hch hρ rfl rfl (by simp)
      (by
        rw [hes, availableReports_eq, hv]
        simp [List.range_eq_range', availAssignments, hd])
      (by simp) (by simp [availAssignments]) (by simp) (by simp) as ⟨r1, out1, hres1, hres2⟩
    simp only [assurancesResult]
    rw [hres1, hres2]
  · simp only [unitResult, WP.spec_ok, assurancesResult]

/-- The hypotheses of `assurances_spec` are satisfiable, and the Ed25519 one is discharged by our
    own proved instance: with jam-lean's Blake2b (`Bridge.model`), the proved `Zip215` Ed25519 over
    jam-lean's SHA-512 (`Bridge.sha512Inst`) and jam-lean's closed-model crypto `JAM.crypto srs`,
    the Rust `assurances` is jam-lean's, for every $\rho$ satisfying `RhoInv`. -/
theorem assurances_model (srs : JamCrypto.Ring.Srs) (params : JAM.Params) (timeout : U32)
    (htimeout : timeout.val = params.assuranceTimeout) (i : AssurancesInput)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : Slice jam_codec.Assurance)
    (hρ : RhoInv rho.val) :
    assurances (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit)
      (jam_ed25519.Zip215.Insts.Jam_ed25519EdVerify Bridge.sha512Inst) timeout i rho xs ⦃ r =>
      assurancesResult r = JAM.assurances params (JAM.crypto srs) (assurancesInput i)
        (availAssignments rho.val) (xs.val.map assurance) ⦄ :=
  assurances_spec _ _ Bridge.hashRefines_model _
    (Refines.JamEd25519.zip215_edVerifyRefines_model srs) params timeout htimeout i rho xs hρ

/-- `assurances_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem assurances_blake2b (srs : JamCrypto.Ring.Srs) (params : JAM.Params) (timeout : U32)
    (htimeout : timeout.val = params.assuranceTimeout) (i : AssurancesInput)
    (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment)) (xs : Slice jam_codec.Assurance)
    (hρ : RhoInv rho.val) :
    assurances jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256
      (jam_ed25519.Zip215.Insts.Jam_ed25519EdVerify Bridge.sha512Inst) timeout i rho xs ⦃ r =>
      assurancesResult r = JAM.assurances params (JAM.crypto srs) (assurancesInput i)
        (availAssignments rho.val) (xs.val.map assurance) ⦄ :=
  assurances_spec _ _ Refines.JamHash.Blake2b.blake2b_hashRefines _
    (Refines.JamEd25519.zip215_edVerifyRefines_model srs) params timeout htimeout i rho xs hρ

end Refines.JamAssurances
