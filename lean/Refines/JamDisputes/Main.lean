import Refines.JamDisputes.Basic
import Mathlib.Data.List.Nodup

/-! # Disputes (`crates/jam-disputes`): the posterior, culprits, faults, $\rho^\ddagger$ and the transition

`disputes_transition_spec`: the Rust `disputes_transition` returns jam-lean's `JAM.disputesTransition`
under the bridges. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamDisputes

open jam_disputes Bridge Bridge.JamCollections Refines.JamCollections Refines.JamCodec Spec.Collections

abbrev HSet := jam_collections.SortedSet (Std.Array U8 32#usize)

theorem mem_sortedSet (s : HSet) (a : List UInt8) :
    a ∈ sortedSet octets32 s ↔ a ∈ s.val.map octets32 := by
  unfold sortedSet; rw [Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]

/-- One insertion, by membership; `hcap`: room for one more. -/
theorem insert_mem_spec (s : HSet) (k : Std.Array U8 32#usize) (h : SetInv octets32 s)
    (hcap : s.val.length < Usize.max) :
    jam_collections.SortedSet.insert jam_collections.ArrayU832.Insts.Jam_collectionsKey s k ⦃ s' =>
      SetInv octets32 s' ∧ ∀ a, a ∈ s'.val.map octets32 ↔ a = octets32 k ∨ a ∈ s.val.map octets32 ⦄ := by
  apply WP.spec_mono (sortedSet_insert_spec _ octets32 octets32_keyRefines s k h hcap)
  rintro s' ⟨h1, h2⟩
  refine ⟨h2, fun a => ?_⟩
  rw [← mem_sortedSet, ← mem_sortedSet, h1, Std.ExtTreeSet.mem_insert]
  constructor
  · rintro (hc | hm)
    · exact Or.inl (Std.LawfulEqCmp.eq_of_compare hc).symm
    · exact Or.inr hm
  · rintro (rfl | hm)
    · exact Or.inl Std.ReflCmp.compare_self
    · exact Or.inr hm

/-- A strictly ascending set whose members all lie in `L` has at most `|L|` elements. -/
theorem length_le_of_mem (s : HSet) (h : SetInv octets32 s) (L : List (List UInt8))
    (hm : ∀ a, a ∈ s.val.map octets32 → a ∈ L) : s.val.length ≤ L.length := by
  have hn : (s.val.map octets32).Nodup := asc_nodup h
  have := List.Nodup.length_le_of_subset hn (fun a ha => hm a ha)
  simpa using this

/-- Copying `s` from index `i` into `out`. -/
theorem copy_loop_spec (s out : HSet) (i : Usize) (hs : SetInv octets32 s) (hi : i.val ≤ s.length)
    (hout : SetInv octets32 out) (hcap : s.val.length < Usize.max)
    (hmem : ∀ a, a ∈ out.val.map octets32 ↔ a ∈ (s.val.take i.val).map octets32) :
    add_judged_loop0 s out i ⦃ out' => SetInv octets32 out' ∧
      ∀ a, a ∈ out'.val.map octets32 ↔ a ∈ s.val.map octets32 ⦄ := by
  unfold add_judged_loop0
  simp only [jam_collections.SortedSet.as_slice, bind_tc_ok, bind_ok]
  split
  · rename_i hlt
    have hlt' : i.val < s.val.length := by simpa [alloc.vec.Vec.deref] using hlt
    step as ⟨a, ha⟩
    have ha' : a = s.val[i.val] := by simpa [alloc.vec.Vec.deref] using ha
    have hlen : out.val.length ≤ i.val := by
      have := length_le_of_mem out hout ((s.val.take i.val).map octets32) (fun a h => (hmem a).mp h)
      simp at this; exact this.1
    step with insert_mem_spec out a hout (by omega) as ⟨out1, h1, h2⟩
    step as ⟨i2, hi2⟩
    step with copy_loop_spec s out1 i2 hs (by scalar_tac) h1 hcap (by
      intro b
      rw [h2, hmem, hi2, List.take_succ_eq_append_getElem hlt', List.map_append, List.mem_append,
        ha']
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      tauto) as ⟨r, hr, hr'⟩
    exact ⟨hr, hr'⟩
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨hout, fun a => ?_⟩
    rw [hmem, List.take_of_length_le (by simpa [alloc.vec.Vec.deref] using hge)]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

/-- Copying `s` into `out` (for $\psi_O$). -/
theorem copy_loop_spec2 (s out : HSet) (i : Usize) (hs : SetInv octets32 s) (hi : i.val ≤ s.length)
    (hout : SetInv octets32 out) (hcap : s.val.length < Usize.max)
    (hmem : ∀ a, a ∈ out.val.map octets32 ↔ a ∈ (s.val.take i.val).map octets32) :
    add_offenders_loop0 s out i ⦃ out' => SetInv octets32 out' ∧
      ∀ a, a ∈ out'.val.map octets32 ↔ a ∈ s.val.map octets32 ⦄ := by
  unfold add_offenders_loop0
  simp only [jam_collections.SortedSet.as_slice, bind_tc_ok, bind_ok]
  split
  · rename_i hlt
    have hlt' : i.val < s.val.length := by simpa [alloc.vec.Vec.deref] using hlt
    step as ⟨a, ha⟩
    have ha' : a = s.val[i.val] := by simpa [alloc.vec.Vec.deref] using ha
    have hlen : out.val.length ≤ i.val := by
      have := length_le_of_mem out hout ((s.val.take i.val).map octets32) (fun a h => (hmem a).mp h)
      simp at this; exact this.1
    step with insert_mem_spec out a hout (by omega) as ⟨out1, h1, h2⟩
    step as ⟨i2, hi2⟩
    step with copy_loop_spec2 s out1 i2 hs (by scalar_tac) h1 hcap (by
      intro b
      rw [h2, hmem, hi2, List.take_succ_eq_append_getElem hlt', List.map_append, List.mem_append,
        ha']
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      tauto) as ⟨r, hr, hr'⟩
    exact ⟨hr, hr'⟩
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨hout, fun a => ?_⟩
    rw [hmem, List.take_of_length_le (by simpa [alloc.vec.Vec.deref] using hge)]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

theorem index_usize_eq {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i = ok v.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

@[step] theorem same_outcome_spec (a b : Outcome) : same_outcome a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold same_outcome; cases a <;> cases b <;> simp

/-- Adding each report hash of outcome `o` in `v` from index `j`. -/
theorem add_loop_spec (s : HSet) (v : Slice (Std.Array U8 32#usize × Outcome)) (o : Outcome)
    (out : HSet) (j : Usize) (hj : j.val ≤ v.length) (hout : SetInv octets32 out)
    (hcap : s.val.length + v.length ≤ Usize.max)
    (hmem : ∀ a, a ∈ out.val.map octets32 ↔
      a ∈ s.val.map octets32 ∨ (a, outcome o) ∈ (v.val.take j.val).map verdictEntry) :
    add_judged_loop1 v o out j ⦃ out' => SetInv octets32 out' ∧ ∀ a, a ∈ out'.val.map octets32 ↔
      a ∈ s.val.map octets32 ∨ (a, outcome o) ∈ v.val.map verdictEntry ⦄ := by
  unfold add_judged_loop1
  dsimp only
  split
  · rename_i hlt
    have hlt' : j.val < v.val.length := by scalar_tac
    rw [index_usize_eq v j hlt']
    simp only [bind_tc_ok, bind_ok]
    generalize hp' : v.val[j.val] = p
    obtain ⟨a, o1⟩ := p
    have htake : v.val.take (j.val + 1) = v.val.take j.val ++ [(a, o1)] := by
      rw [List.take_succ_eq_append_getElem hlt', hp']
    step with same_outcome_spec o1 o as ⟨b, hb⟩
    have hlen : out.val.length ≤ s.val.length + j.val := by
      have := length_le_of_mem out hout (s.val.map octets32 ++ (v.val.take j.val).map (fun p => octets32 p.1))
        (by
          intro x hx
          rcases (hmem x).mp hx with h | h
          · exact List.mem_append_left _ h
          · apply List.mem_append_right
            obtain ⟨q, hq, hq'⟩ := List.mem_map.mp h
            simp only [verdictEntry, Prod.mk.injEq] at hq'
            exact List.mem_map.mpr ⟨q, hq, by rw [← hq'.1, Disputes.hashList_eq_octets32]⟩)
      simp only [List.length_append, List.length_map, List.length_take] at this
      omega
    split
    · rename_i hbt
      have ho : o1 = o := hb.mp hbt
      step with insert_mem_spec out a hout (by scalar_tac) as ⟨out1, h1, h2⟩
      step as ⟨j1, hj1⟩
      step with add_loop_spec s v o out1 j1 (by scalar_tac) h1 hcap (by
        intro x
        rw [h2, hmem, hj1, htake, List.map_append, List.mem_append]
        simp only [List.map_cons, List.map_nil, List.mem_singleton, verdictEntry, Prod.mk.injEq, ho,
          and_true, Disputes.hashList_eq_octets32]
        tauto) as ⟨r, hr, hr'⟩
      exact ⟨hr, hr'⟩
    · rename_i hbt
      have ho : o1 ≠ o := fun h => hbt (hb.mpr h)
      step as ⟨j1, hj1⟩
      step with add_loop_spec s v o out j1 (by scalar_tac) hout hcap (by
        intro x
        rw [hmem, hj1, htake, List.map_append, List.mem_append]
        simp only [List.map_cons, List.map_nil, List.mem_singleton, verdictEntry, Prod.mk.injEq]
        have : ¬ outcome o = outcome o1 := fun h => ho (outcome_injective h).symm
        simp only [this, and_false, or_false]) as ⟨r, hr, hr'⟩
      exact ⟨hr, hr'⟩
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨hout, fun a => ?_⟩
    rw [hmem, List.take_of_length_le (by scalar_tac)]
termination_by v.length - j.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem add_judged_spec (s : HSet) (v : Slice (Std.Array U8 32#usize × Outcome)) (o : Outcome)
    (hs : SetInv octets32 s) (hcap : s.val.length + 16 ≤ Usize.max) (hv : v.length ≤ 16) :
    add_judged s v o ⦃ out => SetInv octets32 out ∧ ∀ a, a ∈ out.val.map octets32 ↔
      a ∈ s.val.map octets32 ∨ (a, outcome o) ∈ v.val.map verdictEntry ⦄ := by
  unfold add_judged
  step with sortedSet_empty_spec _ octets32 as ⟨e, he1, he2⟩
  have hev : e.val = [] := by
    have := congrArg Std.ExtTreeSet.toList he1
    rw [sortedSet_toList _ _ he2] at this
    have h0 : (∅ : Std.ExtTreeSet (List UInt8) compare).toList = [] := Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl
    rw [h0] at this
    exact List.map_eq_nil_iff.mp this
  step with copy_loop_spec s e 0#usize hs (by simp) he2 (by scalar_tac) (by simp [hev]) as ⟨out1, h1, h2⟩
  step with add_loop_spec s v o out1 0#usize (by simp) h1 (by omega) (by simpa using h2) as ⟨r, hr, hr'⟩
  exact ⟨hr, hr'⟩

/-- Adding the culprits' keys from index `c`. -/
theorem add_culprits_loop_spec (s : HSet) (x : jam_codec.Disputes) (out : HSet) (c : Usize)
    (hc : c.val ≤ x.culprits.length) (hout : SetInv octets32 out)
    (hcap : s.val.length + x.culprits.length ≤ Usize.max)
    (hmem : ∀ a, a ∈ out.val.map octets32 ↔
      a ∈ s.val.map octets32 ∨ a ∈ (x.culprits.val.take c.val).map (fun c => octets32 c.key)) :
    add_offenders_loop1 x out c ⦃ r => r.1 = x.faults ∧ SetInv octets32 r.2 ∧
      ∀ a, a ∈ r.2.val.map octets32 ↔
        a ∈ s.val.map octets32 ∨ a ∈ x.culprits.val.map (fun c => octets32 c.key) ⦄ := by
  unfold add_offenders_loop1
  dsimp only
  split
  · rename_i hlt
    have hlt' : c.val < x.culprits.val.length := by scalar_tac
    step as ⟨k, hk⟩
    have hlen : out.val.length ≤ s.val.length + c.val := by
      have := length_le_of_mem out hout (s.val.map octets32 ++ (x.culprits.val.take c.val).map (fun c => octets32 c.key))
        (fun a h => List.mem_append.mpr ((hmem a).mp h))
      simp only [List.length_append, List.length_map, List.length_take] at this
      omega
    step with insert_mem_spec out k.key hout (by scalar_tac) as ⟨out1, h1, h2⟩
    step as ⟨c2, hc2⟩
    step with add_culprits_loop_spec s x out1 c2 (by scalar_tac) h1 hcap (by
      intro b
      rw [h2, hmem, hc2, List.take_succ_eq_append_getElem hlt', List.map_append, List.mem_append, ← hk]
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      tauto) as ⟨r, hr, hr', hr''⟩
    exact ⟨hr, hr', hr''⟩
  · rename_i hge
    rw [WP.spec_ok]
    refine ⟨rfl, hout, fun a => ?_⟩
    rw [hmem, List.take_of_length_le (by scalar_tac)]
termination_by x.culprits.length - c.val
decreasing_by scalar_decr_tac

/-- Adding the faults' keys from index `f`. -/
theorem add_faults_loop_spec (s : HSet) (x : jam_codec.Disputes) (out : HSet) (f : Usize)
    (hf : f.val ≤ x.faults.length) (hout : SetInv octets32 out)
    (hcap : s.val.length + x.culprits.length + x.faults.length ≤ Usize.max)
    (hmem : ∀ a, a ∈ out.val.map octets32 ↔
      a ∈ s.val.map octets32 ∨ a ∈ x.culprits.val.map (fun c => octets32 c.key) ∨
        a ∈ (x.faults.val.take f.val).map (fun c => octets32 c.key)) :
    add_offenders_loop2 x.faults out f ⦃ r => SetInv octets32 r ∧
      ∀ a, a ∈ r.val.map octets32 ↔
        a ∈ s.val.map octets32 ∨ a ∈ x.culprits.val.map (fun c => octets32 c.key) ∨
          a ∈ x.faults.val.map (fun c => octets32 c.key) ⦄ := by
  unfold add_offenders_loop2
  dsimp only
  split
  · rename_i hlt
    have hlt' : f.val < x.faults.val.length := by scalar_tac
    step as ⟨k, hk⟩
    have hlen : out.val.length ≤ s.val.length + x.culprits.val.length + f.val := by
      have := length_le_of_mem out hout (s.val.map octets32 ++ x.culprits.val.map (fun c => octets32 c.key) ++
          (x.faults.val.take f.val).map (fun c => octets32 c.key))
        (fun a h => by simp only [List.mem_append]; have := (hmem a).mp h; tauto)
      simp only [List.length_append, List.length_map, List.length_take] at this
      omega
    step with insert_mem_spec out k.key hout (by scalar_tac) as ⟨out1, h1, h2⟩
    step as ⟨f2, hf2⟩
    step with add_faults_loop_spec s x out1 f2 (by scalar_tac) h1 hcap (by
      intro b
      rw [h2, hmem, hf2, List.take_succ_eq_append_getElem hlt', List.map_append, List.mem_append, ← hk]
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      tauto) as ⟨r, hr, hr'⟩
    exact ⟨hr, hr'⟩
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨hout, fun a => ?_⟩
    rw [hmem, List.take_of_length_le (by scalar_tac)]
termination_by x.faults.length - f.val
decreasing_by scalar_decr_tac

@[step] theorem add_offenders_spec (s : HSet) (x : jam_codec.Disputes) (hs : SetInv octets32 s)
    (hcap : s.val.length + 32 ≤ Usize.max) (hc : x.culprits.length ≤ 16) (hf : x.faults.length ≤ 16) :
    add_offenders s x ⦃ out => SetInv octets32 out ∧ ∀ a, a ∈ out.val.map octets32 ↔
      a ∈ s.val.map octets32 ∨ a ∈ x.culprits.val.map (fun c => octets32 c.key) ∨
        a ∈ x.faults.val.map (fun c => octets32 c.key) ⦄ := by
  unfold add_offenders
  step with sortedSet_empty_spec _ octets32 as ⟨e, he1, he2⟩
  have hev : e.val = [] := by
    have := congrArg Std.ExtTreeSet.toList he1
    rw [sortedSet_toList _ _ he2] at this
    have h0 : (∅ : Std.ExtTreeSet (List UInt8) compare).toList = [] := Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl
    rw [h0] at this
    exact List.map_eq_nil_iff.mp this
  step with copy_loop_spec2 s e 0#usize hs (by simp) he2 (by omega) (by simp [hev]) as ⟨out1, h1, h2⟩
  step with add_culprits_loop_spec s x out1 0#usize (by simp) h1 (by scalar_tac) (by simpa using h2)
    as ⟨fs, out2, hr1, hr2, hr3⟩
  subst hr1
  step with add_faults_loop_spec s x out2 0#usize (by simp) hr2 (by omega) (by simpa using hr3) as ⟨r, hr, hr'⟩
  exact ⟨hr, hr'⟩

theorem state_eq_of_fields (s : DisputesState) (d : JAM.DisputesState)
    (h1 : ∀ a, a ∈ s.good.val.map octets32 ↔ a ∈ d.good)
    (h2 : ∀ a, a ∈ s.bad.val.map octets32 ↔ a ∈ d.bad)
    (h3 : ∀ a, a ∈ s.wonky.val.map octets32 ↔ a ∈ d.wonky)
    (h4 : ∀ a, a ∈ s.offenders.val.map octets32 ↔ a ∈ d.offenders) :
    disputesState s = d := by
  obtain ⟨g, b, w, o⟩ := d
  simp only [disputesState, JAM.DisputesState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Std.ExtTreeSet.ext_mem <;> intro a <;> rw [mem_sortedSet]
  · exact h1 a
  · exact h2 a
  · exact h3 a
  · exact h4 a

theorem keys_map_culprits (x : jam_codec.Disputes) :
    (disputes x).culprits.map (·.key.toList) = x.culprits.val.map (fun c => octets32 c.key) := by
  simp [disputes, culprit, List.map_map, Function.comp_def, ← Disputes.hashList_eq_octets32, hashList]

theorem keys_map_faults (x : jam_codec.Disputes) :
    (disputes x).faults.map (·.key.toList) = x.faults.val.map (fun c => octets32 c.key) := by
  simp [disputes, fault, List.map_map, Function.comp_def, ← Disputes.hashList_eq_octets32, hashList]

/-- $\psi'$: the Rust `posterior` is jam-lean's, and keeps the sets' invariant. -/
@[step] theorem posterior_spec (psi : DisputesState) (hψ : StateInv psi) (hcap : StateCap psi)
    (v : Slice (Std.Array U8 32#usize × Outcome)) (hv : v.length ≤ 16) (x : jam_codec.Disputes)
    (hc : x.culprits.length ≤ 16) (hf : x.faults.length ≤ 16) :
    posterior psi v x ⦃ post => StateInv post ∧
      disputesState post = JAM.disputesPosterior (disputesState psi) (v.val.map verdictEntry) (disputes x) ⦄ := by
  unfold posterior
  step with add_judged_spec psi.good v Outcome.Good hψ.1 hcap.1 hv as ⟨g, hg1, hg2⟩
  step with add_judged_spec psi.bad v Outcome.Bad hψ.2.1 hcap.2.1 hv as ⟨b, hb1, hb2⟩
  step with add_judged_spec psi.wonky v Outcome.Wonky hψ.2.2.1 hcap.2.2.1 hv as ⟨w, hw1, hw2⟩
  step with add_offenders_spec psi.offenders x hψ.2.2.2 hcap.2.2.2 hc hf as ⟨o, ho1, ho2⟩
  refine ⟨⟨hg1, hb1, hw1, ho1⟩, ?_⟩
  apply state_eq_of_fields
  · intro a; rw [Spec.Disputes.mem_posterior_good, hg2]; simp only [disputesState, mem_sortedSet]; rfl
  · intro a; rw [Spec.Disputes.mem_posterior_bad, hb2]; simp only [disputesState, mem_sortedSet]; rfl
  · intro a; rw [Spec.Disputes.mem_posterior_wonky, hw2]; simp only [disputesState, mem_sortedSet]; rfl
  · intro a; rw [Spec.Disputes.mem_posterior_offenders, ho2, keys_map_culprits, keys_map_faults]
    simp only [disputesState, mem_sortedSet]

end Refines.JamDisputes
