import Refines.JamAccumulate.Queue

/-! # The accumulation STF (`crates/jam-accumulate/src/stf.rs`) equals jam-lean's `JAM.accumulate`

Helpers first (each against the jam-lean piece it computes), then `acc_prep_spec` (`Spec.Acc.accPrep`),
the statistics, the queue rotation, and `accumulate_spec`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Stf

open jam_accumulate Bridge Refines.JamAccumulate.Queue

theorem union_all_inner_spec (v : alloc.vec.Vec H32) (s : Slice H32) (j : Usize)
    (hj : j.val ≤ s.length) (hv : Asc v.val) (hfit : v.length + (s.length - j.val) + 1 ≤ Usize.max) :
    stf.union_all_loop0_loop0 v s j ⦃ w => Asc w.val ∧
      (∀ y, y ∈ w.val ↔ y ∈ v.val ∨ y ∈ s.val.drop j.val) ∧
      w.length ≤ v.length + (s.length - j.val) ⦄ := by
  unfold stf.union_all_loop0_loop0
  simp only []
  split
  · step as ⟨a, ha⟩
    step with insert_step v a hv (by scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (union_all_inner_spec v1 s j1 (by scalar_tac) ha1 (by scalar_tac))
    rintro w ⟨haw, hmw, hlw⟩
    have hlt : j.val < s.val.length := by scalar_tac
    refine ⟨haw, fun y => ?_, by scalar_tac⟩
    rw [hmw, hm1, hj1, List.drop_eq_getElem_cons hlt, ← ha]
    simp only [List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    have : s.val.length ≤ j.val := by scalar_tac
    exact ⟨hv, fun y => by simp [List.drop_eq_nil_of_le this], by scalar_tac⟩
termination_by s.length - j.val
decreasing_by scalar_decr_tac

/-- The total size of a list of sets. -/
def totalLen (xs : List jam_codec.HashSet) : Nat := (xs.map (·.val.length)).sum

theorem union_all_outer_spec (xs : Slice jam_codec.HashSet) (v : alloc.vec.Vec H32) (i : Usize)
    (hi : i.val ≤ xs.length) (hv : Asc v.val)
    (hfit : v.length + totalLen (xs.val.drop i.val) + 1 ≤ Usize.max) :
    stf.union_all_loop0 xs v i ⦃ w => Asc w.val ∧
      ∀ y, y ∈ w.val ↔ y ∈ v.val ∨ ∃ x ∈ xs.val.drop i.val, y ∈ x.val ⦄ := by
  unfold stf.union_all_loop0
  simp only []
  split
  · have hlt : i.val < xs.val.length := by scalar_tac
    have hd : xs.val.drop i.val = xs.val[i.val] :: xs.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    step as ⟨hs, hhs⟩
    rw [as_slice_val]
    simp only [bind_ok]
    have hsum : totalLen (xs.val.drop i.val) = hs.val.length + totalLen (xs.val.drop (i.val + 1)) := by
      rw [hd, ← hhs]; simp [totalLen]
    step with union_all_inner_spec v (alloc.vec.Vec.deref hs) 0#usize (by simp) hv
      (by simp [alloc.vec.Vec.deref, Slice.length]; scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨i2, hi2⟩
    have hl' : v1.length ≤ v.length + hs.val.length := by
      simpa [alloc.vec.Vec.deref, Slice.length] using hl1
    apply WP.spec_mono (union_all_outer_spec xs v1 i2 (by scalar_tac) ha1 (by
      rw [hi2]; scalar_tac))
    rintro w ⟨haw, hmw⟩
    refine ⟨haw, fun y => ?_⟩
    rw [hmw, hm1, hi2, hd, ← hhs]
    simp [alloc.vec.Vec.deref]
    tauto
  · simp only [WP.spec_ok]
    have : xs.val.length ≤ i.val := by scalar_tac
    exact ⟨hv, fun y => by simp [List.drop_eq_nil_of_le this]⟩
termination_by xs.length - i.val
decreasing_by scalar_decr_tac

/-- `union_all xs` is a strictly ascending set of exactly the elements of the sets of `xs`. -/
theorem union_all_spec (xs : Slice jam_codec.HashSet) (hfit : totalLen xs.val + 1 ≤ Usize.max) :
    stf.union_all xs ⦃ w => Asc w.val ∧ ∀ y, y ∈ w.val ↔ ∃ x ∈ xs.val, y ∈ x.val ⦄ := by
  unfold stf.union_all
  step with union_all_outer_spec xs (alloc.vec.Vec.new H32) 0#usize (by simp) (by simp [Asc])
    (by simp; scalar_tac) as ⟨v, ha, hm⟩
  step with set_of_spec v ha as ⟨w, hw⟩
  subst hw
  exact ⟨ha, fun y => by simpa using hm y⟩

theorem dict_as_slice_val' (d : jam_codec.HashDict) :
    jam_codec.HashDict.as_slice d = ok (alloc.vec.Vec.deref d) := rfl

/-- `no_deps r`: no prerequisites and no segment-root lookups. -/
theorem no_deps_spec (r : jam_codec.WorkReport) :
    stf.no_deps r ⦃ b => (b = true ↔ r.context.prerequisites.val = [] ∧ r.segment_root_lookup.val = []) ⦄ := by
  unfold stf.no_deps
  rw [as_slice_val]
  simp only [bind_ok]
  step as ⟨b, hb⟩
  have hp : (alloc.vec.Vec.deref r.context.prerequisites).length = r.context.prerequisites.val.length := by
    simp [alloc.vec.Vec.deref, Slice.length]
  rw [hp, List.length_eq_zero_iff] at hb
  split
  · rename_i h1
    rw [dict_as_slice_val']
    simp only [bind_ok]
    step as ⟨c, hc⟩
    have hq : (alloc.vec.Vec.deref r.segment_root_lookup).length = r.segment_root_lookup.val.length := by
      simp [alloc.vec.Vec.deref, Slice.length]
    rw [hq, List.length_eq_zero_iff] at hc
    rw [hc]
    simp only [eq_iff_iff] at hb
    exact ⟨fun h => ⟨hb.mp h1, h⟩, fun h => h.2⟩
  · rename_i h1
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro h
    exact absurd (by rw [hb]; exact h) h1

theorem clone_entry_spec (e : accumulation.ReadyEntry) (he : Bridge.Acc.ReadyInv e) :
    stf.clone_entry e ⦃ r => r = e ⦄ := by
  unfold stf.clone_entry
  step with clone_report_spec e.report he.1 as ⟨w, hw⟩
  step with clone_set_spec e.deps he.2 as ⟨h, hh⟩
  subst hw hh
  rfl

theorem push_flat_inner_spec (out q : alloc.vec.Vec accumulation.ReadyEntry) (j : Usize)
    (hj : j.val ≤ q.length) (hq : ∀ e ∈ q.val, Bridge.Acc.ReadyInv e)
    (hfit : out.length + (q.length - j.val) ≤ Usize.max) :
    stf.push_flat_loop0_loop0 out q j ⦃ w => w.val = out.val ++ q.val.drop j.val ⦄ := by
  unfold stf.push_flat_loop0_loop0
  simp only []
  split
  · have hlt : j.val < q.val.length := by scalar_tac
    step as ⟨e, he⟩
    step with clone_entry_spec e (he ▸ hq _ (List.getElem_mem hlt)) as ⟨e1, he1⟩
    step as ⟨out1, hout1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (push_flat_inner_spec out1 q j1 (by scalar_tac) hq (by scalar_tac))
    intro w hw
    rw [hw, hout1, hj1, he1, he, List.drop_eq_getElem_cons hlt]
    simp
  · simp only [WP.spec_ok]
    have : q.val.length ≤ j.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by q.length - j.val
decreasing_by scalar_decr_tac

/-- The entries of the queues `qs[i..to]`, in order. -/
def flatRange (qs : List (alloc.vec.Vec accumulation.ReadyEntry)) (i t : Nat) :
    List accumulation.ReadyEntry :=
  ((qs.drop i).take (t - i)).flatMap (·.val)

theorem push_flat_outer_spec (out : alloc.vec.Vec accumulation.ReadyEntry)
    (qs : Slice (alloc.vec.Vec accumulation.ReadyEntry)) (t i : Usize) (hi : i.val ≤ t.val)
    (ht : t.val ≤ qs.length) (hq : ∀ q ∈ qs.val, ∀ e ∈ q.val, Bridge.Acc.ReadyInv e)
    (hfit : out.length + (flatRange qs.val i.val t.val).length ≤ Usize.max) :
    stf.push_flat_loop0 out qs t i ⦃ w => w.val = out.val ++ flatRange qs.val i.val t.val ⦄ := by
  unfold stf.push_flat_loop0
  split
  · have hlt : i.val < qs.val.length := by scalar_tac
    have hfr : flatRange qs.val i.val t.val = qs.val[i.val].val ++ flatRange qs.val (i.val + 1) t.val := by
      unfold flatRange
      rw [List.drop_eq_getElem_cons hlt, show t.val - i.val = (t.val - (i.val + 1)) + 1 by scalar_tac,
        List.take_succ_cons, List.flatMap_cons]
    step as ⟨q, hq'⟩
    step with push_flat_inner_spec out q 0#usize (by simp) (hq' ▸ hq _ (List.getElem_mem hlt))
      (by rw [hfr, ← hq'] at hfit; simp [alloc.vec.Vec.length] at hfit ⊢; scalar_tac) as ⟨out1, hout1⟩
    step as ⟨i1, hi1⟩
    apply WP.spec_mono (push_flat_outer_spec out1 qs t i1 (by scalar_tac) ht hq (by
      rw [hfr, ← hq'] at hfit
      have : out1.length = out.length + q.val.length := by
        simp [alloc.vec.Vec.length, hout1]
      rw [hi1]; simp at hfit; scalar_tac))
    intro w hw
    rw [hw, hout1, hi1, hfr, ← hq']
    simp
  · simp only [WP.spec_ok]
    have : t.val ≤ i.val := by scalar_tac
    simp [flatRange, Nat.sub_eq_zero_of_le this]
termination_by t.val - i.val
decreasing_by scalar_decr_tac

/-- Strictly ascending services. -/
def AscN (l : List U32) : Prop := (l.map (·.val)).Pairwise (· < ·)

theorem insert_u32_loop_spec (v : alloc.vec.Vec U32) (s : U32) (p : Usize) (hp : p.val ≤ v.length)
    (hlt : ∀ j (hj : j < v.length), j < p.val → (v.val[j]'(by scalar_tac)).val < s.val) :
    stf.insert_u32_loop v s p ⦃ q => q.val ≤ v.length ∧
      (∀ j (hj : j < v.length), j < q.val → (v.val[j]'(by scalar_tac)).val < s.val) ∧
      (∀ hq : q.val < v.length, s.val ≤ (v.val[q.val]'(by scalar_tac)).val) ⦄ := by
  unfold stf.insert_u32_loop
  simp only []
  split
  · step as ⟨x, hx⟩
    split
    · step as ⟨p1, hp1⟩
      apply insert_u32_loop_spec v s p1 (by scalar_tac)
      intro j hj hj1
      rcases Nat.lt_or_ge j p.val with h | h
      · exact hlt j hj h
      · have : j = p.val := by scalar_tac
        subst this; rw [← hx]; scalar_tac
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, hlt, fun _ => ?_⟩
      rw [← hx]; scalar_tac
  · simp only [WP.spec_ok]
    exact ⟨hp, hlt, fun h => absurd h (by scalar_tac)⟩
termination_by v.length - p.val
decreasing_by scalar_decr_tac

theorem ascN_insert (l : List U32) (s : U32) (p : Nat) (hp : p ≤ l.length) (hl : AscN l)
    (hlt : ∀ j (hj : j < l.length), j < p → l[j].val < s.val)
    (hge : ∀ hq : p < l.length, s.val < l[p].val) :
    AscN (l.take p ++ s :: l.drop p) := by
  unfold AscN at *
  rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons]
  have hsplit := hl
  rw [← List.take_append_drop p l, List.map_append, List.pairwise_append] at hsplit
  refine ⟨hsplit.1, ⟨?_, hsplit.2.1⟩, ?_⟩
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    have hk' : p + k < l.length := by simp at hk; omega
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simpa using hge hk'
    · have h1 := hge (by omega)
      have h2 : l[p].val < l[p + k].val := by
        have := List.pairwise_iff_getElem.mp hl p (p + k) (by simp; omega) (by simp; omega) (by omega)
        simpa using this
      omega
  · intro a ha b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      have hj' : j < p := by simp at hj; omega
      exact hlt j (by omega) hj'
    · exact hsplit.2.2 a ha b hb

theorem insertIdx_take_drop {α : Type} : ∀ (l : List α) (i : Nat) (x : α), i ≤ l.length →
    l.insertIdx i x = l.take i ++ x :: l.drop i
  | l, 0, x, _ => by simp [List.insertIdx_zero]
  | [], i + 1, x, h => by simp at h
  | a :: l, i + 1, x, h => by
    rw [List.insertIdx_succ_cons, insertIdx_take_drop l i x (by simp at h; omega)]
    simp

theorem insert_u32_spec (v : alloc.vec.Vec U32) (s : U32) (hv : AscN v.val)
    (hfit : v.length < Usize.max) :
    stf.insert_u32 v s ⦃ w => AscN w.val ∧ (∀ y, y ∈ w.val ↔ y ∈ v.val ∨ y = s) ∧
      w.length ≤ v.length + 1 ⦄ := by
  unfold stf.insert_u32
  step with insert_u32_loop_spec v s 0#usize (by simp) (fun j _ h => absurd h (by simp))
    as ⟨p, hp1, hp2, hp3⟩
  split
  · rename_i heq
    step as ⟨w, hw⟩
    have hpl : p.val = v.val.length := by scalar_tac
    refine ⟨?_, fun y => ?_, by simp [alloc.vec.Vec.length, hw]⟩
    · rw [hw]
      have := ascN_insert v.val s p.val (by scalar_tac) hv (fun j hj h => hp2 j hj h)
        (fun h => absurd h (by scalar_tac))
      rwa [List.take_of_length_le (by scalar_tac), List.drop_of_length_le (by scalar_tac)] at this
    · rw [hw]; simp
  · step as ⟨x, hx⟩
    have hplt : p.val < v.val.length := by scalar_tac
    split
    · rename_i hne
      step as ⟨w, hw⟩
      have hgt : s.val < (v.val[p.val]'hplt).val := by
        have := hp3 hplt
        have : (v.val[p.val]'hplt) ≠ s := by rw [← hx]; simpa using hne
        have hne' : (v.val[p.val]'hplt).val ≠ s.val := fun h => this (UScalar.eq_of_val_eq h)
        omega
      refine ⟨?_, fun y => ?_, by simp [alloc.vec.Vec.length, hw, List.length_insertIdx]; split <;> omega⟩
      · rw [hw, insertIdx_take_drop _ _ _ (by scalar_tac)]
        exact ascN_insert v.val s p.val (by scalar_tac) hv (fun j hj h => hp2 j hj h) (fun _ => hgt)
      · rw [hw, List.mem_insertIdx (by scalar_tac)]
        tauto
    · rename_i heq
      simp only [WP.spec_ok]
      have : v.val[p.val]'hplt = s := by
        rw [← hx]; exact UScalar.eq_of_val_eq (by simpa using heq)
      refine ⟨hv, fun y => ⟨fun h => Or.inl h, fun h => h.elim id (fun e => e ▸ this ▸ List.getElem_mem hplt)⟩,
        by omega⟩

end Refines.JamAccumulate.Stf
