import Generated.JamBlock.Funs
import Refines.JamAccumulate.Queue
import Refines.JamCollections
import Bridge.JamBlockType

/-! # `collect_inputs`: the $\mathbf{E}_G$ and $\mathbf{E}_A$ reads after the guarantees transition

`collect_inputs x` returns, in extrinsic order:
- each guarantee's (package hash, segment root) and (core, authorizer hash);
- each guarantee's report;
- each assurance's validator index and bitfield.

These are the lists jam-lean's `afterGuarantees` reads as `X.guarantees.map …` and
`X.assurances.map …`. Stated as Rust equalities, so `after_guarantees`'s theorem can bridge them as
it needs. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Inputs

open jam_block Bridge

/-- The $(p, e)$ a guarantee's report contributes to recent history. -/
def repOf (g : jam_codec.Guarantee) : jam_history.Reported :=
  { package := g.report.spec.package_hash, segment_root := g.report.spec.segment_root }

/-- The $(c, a)$ a guarantee's report contributes to the authorizations. -/
def usedOf (g : jam_codec.Guarantee) : jam_authorization.UsedAuth :=
  { core := g.report.core, authorizer := g.report.authorizer_hash }

theorem collect_guarantees_loop_spec (xs : Slice jam_codec.Guarantee)
    (hs : ∀ g ∈ xs.val, ReportSorted g.report) (inp : import.Inputs) (i : Usize)
    (hi : i.val ≤ xs.val.length) (hl1 : inp.reported.val.length = i.val)
    (hl2 : inp.used.val.length = i.val) (hl3 : inp.incoming.val.length = i.val) :
    import.collect_guarantees_loop xs inp i ⦃ r =>
      r.reported.val = inp.reported.val ++ (xs.val.drop i.val).map repOf ∧
      r.used.val = inp.used.val ++ (xs.val.drop i.val).map usedOf ∧
      r.incoming.val = inp.incoming.val ++ (xs.val.drop i.val).map (·.report) ∧
      r.assurers = inp.assurers ∧ r.bitfields = inp.bitfields ⦄ := by
  unfold import.collect_guarantees_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨g, hg⟩
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    have hgs : ReportSorted g.report := hs g (by rw [hg]; exact List.getElem_mem _)
    step with Refines.JamAccumulate.Queue.clone_report_spec g.report hgs as ⟨wr, hwr⟩
    step as ⟨v2, hv2⟩
    step as ⟨i2, hi2⟩
    step with collect_guarantees_loop_spec xs hs { inp with reported := v, used := v1, incoming := v2 } i2 (by scalar_tac) (by simp [hv]; scalar_tac)
      (by simp [hv1]; scalar_tac) (by simp [hv2]; scalar_tac) as ⟨r, h1, h2, h3, h4, h5⟩
    have hd : xs.val.drop i.val = g :: xs.val.drop i2.val := by
      rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), hg, hi2]
    refine ⟨?_, ?_, ?_, h4, h5⟩
    · rw [h1, hv, hd]; simp [repOf]
    · rw [h2, hv1, hd]; simp [usedOf]
    · rw [h3, hv2, hd, hwr]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem collect_assurances_loop_spec (xs : Slice jam_codec.Assurance) (inp : import.Inputs)
    (i : Usize) (hi : i.val ≤ xs.val.length) (hl1 : inp.assurers.val.length = i.val)
    (hl2 : inp.bitfields.val.length = i.val) :
    import.collect_assurances_loop xs inp i ⦃ r =>
      r.assurers.val = inp.assurers.val ++ (xs.val.drop i.val).map (·.assurer) ∧
      r.bitfields.val = inp.bitfields.val ++ (xs.val.drop i.val).map (·.bitfield) ∧
      r.reported = inp.reported ∧ r.used = inp.used ∧ r.incoming = inp.incoming ⦄ := by
  unfold import.collect_assurances_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    have hc : alloc.vec.CloneVec.clone core.clone.CloneBool a.bitfield = ok a.bitfield := by
      have := Refines.JamCollections.cloneId_vec (inst := core.clone.CloneBool)
        (by intro x; simp) a.bitfield
      simpa [core.clone.CloneallocvecVec] using this
    rw [hc]
    step as ⟨v2, hv2⟩
    step as ⟨i2, hi2⟩
    step with collect_assurances_loop_spec xs { inp with assurers := v, bitfields := v2 } i2 (by scalar_tac) (by simp [hv]; scalar_tac)
      (by simp [hv2]; scalar_tac) as ⟨r, h1, h2, h3, h4, h5⟩
    have hd : xs.val.drop i.val = a :: xs.val.drop i2.val := by
      rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac), ha, hi2]
    refine ⟨?_, ?_, h3, h4, h5⟩
    · rw [h1, hv, hd]; simp
    · rw [h2, hv2, hd]; simp
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

/-- **`collect_inputs x`** is the extrinsic's projections, in order. -/
theorem collect_inputs_spec (x : jam_codec.Extrinsic) (hs : ∀ g ∈ x.guarantees.val, ReportSorted g.report) :
    import.collect_inputs x ⦃ r =>
      r.reported.val = x.guarantees.val.map repOf ∧
      r.used.val = x.guarantees.val.map usedOf ∧
      r.incoming.val = x.guarantees.val.map (·.report) ∧
      r.assurers.val = x.assurances.val.map (·.assurer) ∧
      r.bitfields.val = x.assurances.val.map (·.bitfield) ⦄ := by
  unfold import.collect_inputs import.collect_guarantees import.collect_assurances
  have hd : ∀ {α} (v : alloc.vec.Vec α), (alloc.vec.Vec.deref v).val = v.val := by
    intro α v; unfold alloc.vec.Vec.deref; simp
  step with collect_guarantees_loop_spec (alloc.vec.Vec.deref x.guarantees) (by rw [hd]; exact hs)
    { reported := alloc.vec.Vec.new _, used := alloc.vec.Vec.new _, incoming := alloc.vec.Vec.new _,
      assurers := alloc.vec.Vec.new _, bitfields := alloc.vec.Vec.new _ } 0#usize (by simp) (by simp) (by simp) (by simp) as ⟨inp, h1, h2, h3, h4, h5⟩
  step with collect_assurances_loop_spec (alloc.vec.Vec.deref x.assurances) inp 0#usize (by simp)
    (by simp [h4]) (by simp [h5]) as ⟨r, g1, g2, g3, g4, g5⟩
  have z : (0#usize : Usize).val = 0 := rfl
  simp only [hd, z, List.drop_zero] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [g3, h1]; simp
  · rw [g4, h2]; simp
  · rw [g5, h3]; simp
  · rw [g1, h4]; simp
  · rw [g2, h5]; simp

end Refines.JamBlock.Inputs
