import Refines.JamAssurances.Main

/-! # Assurances (`crates/jam-assurances`): the order invariants of the result

`assurances_rhoInv`: on success, the posterior $\rho^\ddagger$ satisfies `RhoInv` again and every available
report carries `ReportSorted`, given `RhoInv` of the prior $\rho$. With `disputes_rhoInv` (jam-disputes)
and `guarantees_rhoInv` (jam-reports) this discharges `RhoInv` along $\rho \to \rho^\dagger \to \rho^\ddagger \to \rho'$. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAssurances

open jam_assurances Bridge Refines.JamCodec

theorem rhoInv_append_none (l : List (Option jam_codec.AvailAssignment)) (h : RhoInv l) :
    RhoInv (l ++ [none]) := by
  intro o ho a hoa
  rcases List.mem_append.mp ho with ho | ho
  · exact h o ho a hoa
  · simp at ho; subst ho; cases hoa

theorem rhoInv_append_mem (l rho0 : List (Option jam_codec.AvailAssignment)) (h : RhoInv l)
    (h0 : RhoInv rho0) (x : Option jam_codec.AvailAssignment) (hx : x ∈ rho0) :
    RhoInv (l ++ [x]) := by
  intro o ho a hoa
  rcases List.mem_append.mp ho with ho | ho
  · exact h o ho a hoa
  · simp at ho; subst ho; exact h0 _ hx a hoa

/-- The loop of `assurances`, for the order invariants only. -/
theorem assurances_loop_inv (timeout slot : U32) (xs : Slice jam_codec.Assurance) (v : Usize)
    (es : alloc.vec.Vec (alloc.vec.Vec U8)) (changed : Bool)
    (rho0 : List (Option jam_codec.AvailAssignment)) (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (r : alloc.vec.Vec jam_codec.WorkReport) (out : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (c : Usize) (hinv : RhoInv rho0)
    (hlen : rho.val.length = rho0.length) (hdrop : rho.val.drop c.val = rho0.drop c.val)
    (hc : c.val ≤ rho0.length) (hrs : ∀ x ∈ r.val, ReportSorted x) (hro : RhoInv out.val)
    (hrl : r.val.length ≤ c.val) (hol : out.val.length = c.val) :
    assurances_loop timeout slot xs v es changed rho r out c ⦃ res =>
      (∀ x ∈ res.1.val, ReportSorted x) ∧ RhoInv res.2.val ⦄ := by
  unfold assurances_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : c.val < rho0.length := by rw [← hlen]; scalar_tac
    have hrc : rho.val[c.val]'(by omega) = rho0[c.val] := by
      have h1 := congrArg (fun l => l[0]?) hdrop
      simp only [List.getElem?_drop, Nat.add_zero] at h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt'] at h1
      simpa using h1
    step as ⟨o, back, ho, hback⟩
    rw [hrc] at ho
    have hom : o ∈ rho0 := by rw [ho]; exact List.getElem_mem _
    have hpush : out.val.length < Usize.max := by have := hlen; scalar_tac
    have hrpush : r.val.length < Usize.max := by have := hlen; scalar_tac
    -- every branch pushes `none` or `o` onto `out`, and at most `o`'s report onto `r`
    have fin : ∀ (r2 : alloc.vec.Vec jam_codec.WorkReport) (out2 : alloc.vec.Vec (Option jam_codec.AvailAssignment))
        (x : Option jam_codec.AvailAssignment),
        (∀ y ∈ r2.val, ReportSorted y) → r2.val.length ≤ c.val + 1 →
        out2.val = out.val ++ [x] → (x = none ∨ x = o) →
        ((∀ y ∈ r2.val, ReportSorted y) ∧ r2.val.length ≤ c.val + 1 ∧ RhoInv out2.val ∧
          out2.val.length = c.val + 1) := by
      intro r2 out2 x h1 h2 h3 h4
      refine ⟨h1, h2, ?_, by simp [h3, hol]⟩
      rw [h3]
      rcases h4 with h4 | h4
      · subst h4; exact rhoInv_append_none _ hro
      · subst h4; exact rhoInv_append_mem _ _ hro hinv _ hom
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
        t.1 = back none ∧ (∀ y ∈ t.2.1.val, ReportSorted y) ∧ t.2.1.val.length ≤ c.val + 1 ∧
        RhoInv t.2.2.val ∧ t.2.2.val.length = c.val + 1 ⦄ := by
      rcases o with _ | p
      · step as ⟨out2, hout2⟩
        exact (fin r out2 none hrs (by omega) hout2 (Or.inl rfl))
      · obtain ⟨hs, hfit⟩ := hinv _ hom p rfl
        step with available_spec xs c v as ⟨b, hb⟩
        split
        · step as ⟨r2, hr2⟩
          step as ⟨out2, hout2⟩
          refine fin r2 out2 none ?_ (by simp [hr2]; omega) hout2 (Or.inl rfl)
          intro y hy
          rw [hr2] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hrs y hy
          · simp at hy; subst hy; exact hs
        · step with encoding_spec p.guarantee.report hs hfit as ⟨w, hw⟩
          step with contains_bytes_loop_spec (alloc.vec.Vec.deref es) (alloc.vec.Vec.deref w) 0#usize
            (by simp) as ⟨b1, hb1⟩
          split
          · step as ⟨out2, hout2⟩
            exact (fin r out2 none hrs (by omega) hout2 (Or.inl rfl))
          · step as ⟨i2, hi2⟩
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            have h32a : p.time.val < 2 ^ 32 := p.time.hBounds
            have h32b : timeout.val < 2 ^ 32 := timeout.hBounds
            have : i3.val + i4.val ≤ U64.max := by
              rw [hi3, hi4, U64.max_eq]; simp; omega
            step as ⟨i5, hi5⟩
            split
            · step as ⟨out2, hout2⟩
              exact (fin r out2 none hrs (by omega) hout2 (Or.inl rfl))
            · split
              · step as ⟨out2, hout2⟩
                exact (fin r out2 none hrs (by omega) hout2 (Or.inl rfl))
              · step as ⟨out2, hout2⟩
                exact (fin r out2 (some p) hrs (by omega) hout2 (Or.inr rfl))
    apply Aeneas.Std.WP.spec_bind hstep
    rintro ⟨rho1, r1, out1⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    step as ⟨c1, hc1⟩
    have hrho1 : rho1.val = rho.val.set c.val none := by rw [h1, hback]; simp
    exact assurances_loop_inv timeout slot xs v es changed rho0 rho1 r1 out1 c1 hinv
      (by rw [hrho1]; simpa using hlen)
      (by
        rw [hrho1, hc1, drop_set_succ]
        have := congrArg (List.drop 1) hdrop
        simpa [List.drop_drop, Nat.add_comm] using this)
      (by rw [hc1]; omega) h2 h4 (by rw [hc1]; omega) (by rw [hc1]; omega)
  · simp only [WP.spec_ok]
    exact ⟨hrs, hro⟩
termination_by rho0.length - c.val
decreasing_by scalar_decr_tac

/-- **The order invariants survive the assurances transition**: for a prior $\rho$ satisfying
    `RhoInv` (and the same hash and Ed25519 hypotheses as `assurances_spec`), on success the posterior
    $\rho^\ddagger$ satisfies `RhoInv` and every available report $\mathbf{R}$ satisfies `ReportSorted`. -/
theorem assurances_rhoInv {Hs E : Type} (hinst : jam_hash.Blake2b256 Hs) (einst : jam_ed25519.EdVerify E)
    (hH : HashRefines hinst.hash256) (c : JAM.Crypto) (hE : EdVerifyRefines einst.ed_verify c)
    (timeout : U32) (i : AssurancesInput) (rho : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (xs : Slice jam_codec.Assurance) (hρ : RhoInv rho.val) :
    assurances hinst einst timeout i rho xs ⦃ r => ∀ R out, r = .Ok (R, out) →
      (∀ x ∈ R.val, ReportSorted x) ∧ RhoInv out.val ⦄ := by
  unfold assurances
  have hd : (alloc.vec.Vec.deref rho).val = rho.val := by simp [alloc.vec.Vec.deref]
  step with check_all_loop_spec hinst einst hH c hE i (alloc.vec.Vec.deref rho) xs none 0#usize (by simp)
    as ⟨r, hr⟩
  rcases r with _ | e
  · step with available_encodings_loop_spec (alloc.vec.Vec.deref rho) xs (alloc.vec.Vec.len i.active_ed)
      (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) (by rw [hd]; exact hρ) as ⟨es, hes⟩
    step as ⟨i1, hi1⟩
    have h := assurances_loop_inv timeout i.slot xs (alloc.vec.Vec.len i.active_ed) es
      (alloc.vec.Vec.len i.active_ed != i1) rho.val rho (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      hρ rfl rfl (by simp) (by simp) (by intro o ho; simp at ho) (by simp) (by simp)
    step with h as ⟨r1, out1, h1, h2⟩
    intro R out he
    cases he
    exact ⟨h1, h2⟩
  · simp only [WP.spec_ok]
    intro R out he; cases he

end Refines.JamAssurances
