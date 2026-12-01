import Refines.JamAccumulate.Queue
import Refines.JamAccumulate.Seq
import Spec.AccumulateTop
import Spec.AccGas
import Refines.JamReports.Main

/-! # The accumulation STF (`crates/jam-accumulate/src/stf.rs`) equals jam-lean's `JAM.accumulate`

Helpers first (each against the jam-lean piece it computes), then `acc_prep_spec` (`Spec.Acc.accPrep`),
the statistics, the queue rotation, and `accumulate_spec`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Stf

open jam_accumulate Bridge Bridge.JamCollections Refines.JamCollections Refines.JamAccumulate.Queue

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

/-! ## θ′: the outputs as a set, in ascending order -/

abbrev Out := U32 × H32

/-- An output as jam-lean's pair (`Bridge.Acc.outputOf`, with the hash as `hashList`). -/
theorem outputOf_eq (o : Out) : Bridge.Acc.outputOf o = (o.1.val, hashList o.2) := by
  unfold Bridge.Acc.outputOf Bridge.hashList Bridge.Acc.octetsOf Bridge.ablob; simp

/-- Strictly ascending outputs, in jam-lean's order on `(service, hash)` pairs. -/
def AscO (l : List Out) : Prop :=
  (l.map Bridge.Acc.outputOf).Pairwise (fun a b => compare a b = .lt)

theorem out_lt_spec (a b : Out) :
    stf.out_lt a b ⦃ r => (r = true ↔ compare (Bridge.Acc.outputOf a) (Bridge.Acc.outputOf b) = .lt) ⦄ := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  unfold stf.out_lt
  rw [outputOf_eq, outputOf_eq]
  show (if i < j then ok true else if i = j then queue.hash_lt x y else ok false) ⦃ r =>
    (r = true ↔ (compare i.val j.val).then (compare (hashList x) (hashList y)) = .lt) ⦄
  split
  · rename_i h
    have : compare i.val j.val = .lt := Nat.compare_eq_lt.mpr (by scalar_tac)
    simp [this]
  · split
    · rename_i _ h
      have hij : i.val = j.val := by scalar_tac
      rw [hij, show compare j.val j.val = .eq from Nat.compare_eq_eq.mpr rfl, Ordering.then]
      exact hash_lt_spec x y
    · rename_i h1 h2
      have : compare i.val j.val = .gt := Nat.compare_eq_gt.mpr (by
        have : i.val ≠ j.val := fun e => h2 (UScalar.eq_of_val_eq e)
        scalar_tac)
      simp [this, Ordering.then]

/-- Output pairs are totally ordered: neither below the other means equal. -/
theorem out_eq_of_not_lt (a b : Out) (h1 : compare (Bridge.Acc.outputOf a) (Bridge.Acc.outputOf b) ≠ .lt)
    (h2 : compare (Bridge.Acc.outputOf b) (Bridge.Acc.outputOf a) ≠ .lt) : a = b := by
  apply Bridge.Acc.outputOf_injective
  rcases h : compare (Bridge.Acc.outputOf a) (Bridge.Acc.outputOf b) with _ | _ | _
  · exact absurd h h1
  · exact Std.LawfulEqCmp.eq_of_compare h
  · rw [Std.OrientedCmp.gt_iff_lt] at h; exact absurd h h2

theorem ascO_insert (l : List Out) (x : Out) (p : Nat) (hp : p ≤ l.length) (hl : AscO l)
    (hlt : ∀ j (hj : j < l.length), j < p →
      compare (Bridge.Acc.outputOf l[j]) (Bridge.Acc.outputOf x) = .lt)
    (hge : ∀ hq : p < l.length, compare (Bridge.Acc.outputOf x) (Bridge.Acc.outputOf l[p]) = .lt) :
    AscO (l.take p ++ x :: l.drop p) := by
  unfold AscO at *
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
      have h2 := List.pairwise_iff_getElem.mp hl p (p + k) (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_map] at h2
      exact Std.TransCmp.lt_trans h1 h2
  · intro a ha b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_take]
      have hj' : j < p := by simp at hj; omega
      exact hlt j (by omega) hj'
    · exact hsplit.2.2 a ha b hb

theorem sort_outputs_find_spec (out : alloc.vec.Vec Out) (x : Out) (p : Usize) (hp : p.val ≤ out.length)
    (hlt : ∀ j (hj : j < out.length), j < p.val →
      compare (Bridge.Acc.outputOf (out.val[j]'(by scalar_tac))) (Bridge.Acc.outputOf x) = .lt) :
    stf.sort_outputs_loop0_loop0 out x p ⦃ q => q.val ≤ out.length ∧
      (∀ j (hj : j < out.length), j < q.val →
        compare (Bridge.Acc.outputOf (out.val[j]'(by scalar_tac))) (Bridge.Acc.outputOf x) = .lt) ∧
      (∀ hq : q.val < out.length,
        compare (Bridge.Acc.outputOf (out.val[q.val]'(by scalar_tac))) (Bridge.Acc.outputOf x) ≠ .lt) ⦄ := by
  unfold stf.sort_outputs_loop0_loop0
  simp only []
  split
  · step as ⟨y, hy⟩
    step with out_lt_spec y x as ⟨b, hb⟩
    split
    · step as ⟨p2, hp2⟩
      apply sort_outputs_find_spec out x p2 (by scalar_tac)
      intro j hj hj1
      rcases Nat.lt_or_ge j p.val with h | h
      · exact hlt j hj h
      · have : j = p.val := by scalar_tac
        subst this; rw [← hy]; exact hb.mp ‹_›
    · simp only [WP.spec_ok]
      refine ⟨by scalar_tac, hlt, fun _ h => ?_⟩
      rw [← hy] at h; exact ‹¬ b = true› (hb.mpr h)
  · simp only [WP.spec_ok]
    exact ⟨hp, hlt, fun h => absurd h (by scalar_tac)⟩
termination_by out.length - p.val
decreasing_by scalar_decr_tac

theorem sort_outputs_loop_spec (b : Slice Out) (out : alloc.vec.Vec Out) (i : Usize)
    (hi : i.val ≤ b.length) (hout : AscO out.val)
    (hfit : out.length + (b.length - i.val) < Usize.max) :
    stf.sort_outputs_loop0 b out i ⦃ w => AscO w.val ∧
      ∀ y, y ∈ w.val ↔ y ∈ out.val ∨ y ∈ b.val.drop i.val ⦄ := by
  unfold stf.sort_outputs_loop0
  simp only []
  split
  · have hlt : i.val < b.val.length := by scalar_tac
    have hd : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) := List.drop_eq_getElem_cons hlt
    step as ⟨x, hx⟩
    step with sort_outputs_find_spec out x 0#usize (by simp) (fun j _ h => absurd h (by simp))
      as ⟨p, hp1, hp2, hp3⟩
    -- the next `out`
    have key : ∀ out1 : alloc.vec.Vec Out, (AscO out1.val ∧ (∀ y, y ∈ out1.val ↔ y ∈ out.val ∨ y = x) ∧
        out1.length ≤ out.length + 1) →
        (do let i3 ← i + 1#usize; stf.sort_outputs_loop0 b out1 i3) ⦃ w => AscO w.val ∧
          ∀ y, y ∈ w.val ↔ y ∈ out.val ∨ y ∈ b.val.drop i.val ⦄ := by
      rintro out1 ⟨ha1, hm1, hl1⟩
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (sort_outputs_loop_spec b out1 i3 (by scalar_tac) ha1 (by scalar_tac))
      rintro w ⟨haw, hmw⟩
      refine ⟨haw, fun y => ?_⟩
      rw [hmw, hm1, hi3, hd, ← hx]
      simp only [List.mem_cons]
      tauto
    split
    · step as ⟨out1, hout1⟩
      apply key out1
      have hpl : p.val = out.val.length := by scalar_tac
      refine ⟨?_, fun z => ?_, by simp [alloc.vec.Vec.length, hout1]⟩
      · rw [hout1]
        have := ascO_insert out.val x p.val (by scalar_tac) hout (fun j hj h => hp2 j hj h)
          (fun h => absurd h (by scalar_tac))
        rwa [List.take_of_length_le (by scalar_tac), List.drop_of_length_le (by scalar_tac)] at this
      · rw [hout1]; simp
    · have hpl : p.val < out.val.length := by
        have : p.val ≠ out.val.length := fun e => ‹¬ p = out.len› (by scalar_tac)
        scalar_tac
      step as ⟨y, hy⟩
      step with out_lt_spec x y as ⟨c, hc⟩
      split
      · step as ⟨out1, hout1⟩
        apply key out1
        refine ⟨?_, fun z => ?_, by simp [alloc.vec.Vec.length, hout1, List.length_insertIdx]; split <;> omega⟩
        · rw [hout1, insertIdx_take_drop _ _ _ (by scalar_tac)]
          exact ascO_insert out.val x p.val (by scalar_tac) hout (fun j hj h => hp2 j hj h)
            (fun _ => by rw [← hy]; exact hc.mp ‹_›)
        · rw [hout1, List.mem_insertIdx (by scalar_tac)]; tauto
      · simp only [bind_ok]
        apply key out
        have heq : out.val[p.val]'hpl = x :=
          out_eq_of_not_lt _ _ (hp3 hpl) (fun h => ‹¬ c = true› (hc.mpr (hy ▸ h)))
        exact ⟨hout, fun z => ⟨Or.inl, fun h => h.elim id (fun e => e ▸ heq ▸ List.getElem_mem hpl)⟩,
          by omega⟩
  · simp only [WP.spec_ok]
    have : b.val.length ≤ i.val := by scalar_tac
    exact ⟨hout, fun y => by simp [List.drop_eq_nil_of_le this]⟩
termination_by b.length - i.val
decreasing_by scalar_decr_tac

/-- A set of outputs built from a strictly ascending list lists that list. -/
theorem toList_ofList_of_sorted_out (l : List (Nat × List UInt8))
    (h : l.Pairwise (fun a b => compare a b = .lt)) :
    (Std.ExtTreeSet.ofList l : JAM.Provisions).toList = l := by
  have hord := (Std.ExtTreeSet.ofList l : JAM.Provisions).ordered_toList
  have hnd : ∀ l' : List (Nat × List UInt8), l'.Pairwise (fun a b => compare a b = .lt) → l'.Nodup := by
    intro l' hl'
    exact hl'.imp (fun {a b} hab heq => by subst heq; simp at hab)
  have hperm : (Std.ExtTreeSet.ofList l : JAM.Provisions).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (hnd _ hord) (hnd _ h)]
    intro k
    simp [Std.ExtTreeSet.mem_toList, Std.ExtTreeSet.mem_ofList]
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hord h
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

/-- **θ′**: `sort_outputs b` lists jam-lean's set of the outputs, in ascending order. -/
theorem sort_outputs_spec (b : Slice Out) (hfit : b.length < Usize.max) :
    stf.sort_outputs b ⦃ w => AscO w.val ∧
      w.val.map Bridge.Acc.outputOf =
        (Std.ExtTreeSet.ofList (b.val.map Bridge.Acc.outputOf) : JAM.Provisions).toList ⦄ := by
  unfold stf.sort_outputs
  apply WP.spec_mono (sort_outputs_loop_spec b (alloc.vec.Vec.new Out) 0#usize (by simp)
    (by simp [AscO]) (by simp; scalar_tac))
  rintro w ⟨ha, hm⟩
  refine ⟨ha, ?_⟩
  have hsets : (Std.ExtTreeSet.ofList (b.val.map Bridge.Acc.outputOf) : JAM.Provisions) =
      Std.ExtTreeSet.ofList (w.val.map Bridge.Acc.outputOf) := by
    apply Std.ExtTreeSet.ext_mem
    intro k
    simp only [Std.ExtTreeSet.mem_ofList, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).mpr (Or.inr (by simpa using hy)), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases (hm y).mp hy with h | h
      · simp at h
      · exact ⟨y, by simpa using h, rfl⟩
  rw [hsets, toList_ofList_of_sorted_out _ ha]

/-! ## The setup (`acc_prep`) -/

/-- jam-lean's test for $\mathbf{R}^!$ on a bridged report is the Rust `no_deps`. -/
theorem set_isEmpty_ofList (l : List (List UInt8)) :
    (Std.ExtTreeSet.ofList l : JAM.OctetSet).isEmpty = l.isEmpty := by
  rw [← Std.ExtTreeSet.isEmpty_toList]
  cases l with
  | nil => simp
  | cons a t =>
    have : a ∈ (Std.ExtTreeSet.ofList (a :: t) : JAM.OctetSet).toList := by
      simp [Std.ExtTreeSet.mem_toList, Std.ExtTreeSet.mem_ofList]
    cases h : (Std.ExtTreeSet.ofList (a :: t) : JAM.OctetSet).toList with
    | nil => rw [h] at this; simp at this
    | cons _ _ => rfl

theorem dict_isEmpty_ofList (l : List (List UInt8 × List UInt8)) :
    (Std.ExtTreeMap.ofList l : JAM.OctetDict).isEmpty = l.isEmpty := by
  rw [← Std.ExtTreeMap.isEmpty_keys]
  cases l with
  | nil => simp
  | cons a t =>
    have : a.1 ∈ (Std.ExtTreeMap.ofList (a :: t) : JAM.OctetDict).keys := by
      simp [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_ofList]
    cases h : (Std.ExtTreeMap.ofList (a :: t) : JAM.OctetDict).keys with
    | nil => rw [h] at this; simp at this
    | cons _ _ => rfl

theorem noDeps_bridge (r : jam_codec.WorkReport) :
    decide ((workReport r).context.prerequisites.isEmpty ∧ (workReport r).segmentRootLookup.isEmpty) =
      decide (r.context.prerequisites.val = [] ∧ r.segment_root_lookup.val = []) := by
  simp only [workReport, refineContext, hashSet, hashDict, set_isEmpty_ofList, dict_isEmpty_ofList,
    List.isEmpty_iff, List.map_eq_nil_iff]

/-- The Rust test for $\mathbf{R}^!$, as a `Bool`. -/
def nd (r : jam_codec.WorkReport) : Bool :=
  decide (r.context.prerequisites.val = [] ∧ r.segment_root_lookup.val = [])

/-- The sizes a report's dependency set can reach. -/
def depLen (r : jam_codec.WorkReport) : Nat :=
  r.context.prerequisites.length + r.segment_root_lookup.length

theorem acc_prep_loop0_spec (reports : Slice jam_codec.WorkReport) (rb : alloc.vec.Vec jam_codec.WorkReport)
    (wd : alloc.vec.Vec accumulation.ReadyEntry) (i : Usize) (hi : i.val ≤ reports.length)
    (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hdep : ∀ r ∈ reports.val, depLen r + 1 ≤ Usize.max)
    (hfit : rb.length + wd.length + (reports.length - i.val) < Usize.max) :
    stf.acc_prep_loop0 reports rb wd i ⦃ x =>
      x.1.val = rb.val ++ (reports.val.drop i.val).filter nd ∧
      x.2.val.map Bridge.Acc.readyEntryOf = wd.val.map Bridge.Acc.readyEntryOf ++
        ((reports.val.drop i.val).filter (fun r => !nd r)).map (fun r => JAM.deps (workReport r)) ∧
      (∀ e ∈ x.2.val, e ∈ wd.val ∨ Bridge.Acc.ReadyInv e) ⦄ := by
  unfold stf.acc_prep_loop0
  simp only []
  split
  · have hlt : i.val < reports.val.length := by scalar_tac
    have hd : reports.val.drop i.val = reports.val[i.val] :: reports.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    step as ⟨w, hw⟩
    have hwm : w ∈ reports.val := hw ▸ List.getElem_mem hlt
    step with no_deps_spec w as ⟨b, hb⟩
    have hnd : nd w = b := by
      unfold nd; cases b <;> simp_all
    split
    · rename_i hbt
      step with clone_report_spec w (hrep w hwm) as ⟨w1, hw1⟩
      step as ⟨rb2, hrb2⟩
      step as ⟨i2, hi2⟩
      have hdec : reports.length - i2.val < reports.length - i.val := by scalar_tac
      apply WP.spec_mono (acc_prep_loop0_spec reports rb2 wd i2 (by scalar_tac) hrep hdep
        (by simp [alloc.vec.Vec.length, hrb2] at hfit ⊢; scalar_tac))
      rintro ⟨x1, x2⟩ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, h3⟩
      · rw [h1, hrb2, hi2, hd, ← hw, hw1, List.filter_cons, hnd]; simp [hbt]
      · rw [h2, hi2, hd, ← hw, List.filter_cons, hnd, hbt]; simp
    · rename_i hbf
      step with deps_spec w (hrep w hwm) (by have := hdep w hwm; unfold depLen at this; scalar_tac)
        as ⟨e, he1, he2⟩
      step as ⟨wd2, hwd2⟩
      step as ⟨i2, hi2⟩
      have hdec : reports.length - i2.val < reports.length - i.val := by scalar_tac
      apply WP.spec_mono (acc_prep_loop0_spec reports rb wd2 i2 (by scalar_tac) hrep hdep
        (by simp [alloc.vec.Vec.length, hwd2] at hfit ⊢; scalar_tac))
      rintro ⟨x1, x2⟩ ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, fun e' he' => ?_⟩
      · rw [h1, hi2, hd, ← hw, List.filter_cons, hnd]; simp [hbf]
      · rw [h2, hwd2, hi2, hd, ← hw, List.filter_cons, hnd]; simp [hbf, he1]
      · rcases h3 e' he' with h | h
        · rw [hwd2] at h
          simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact Or.inl h
          · exact Or.inr he2
        · exact Or.inr h
  · simp only [WP.spec_ok]
    have : reports.val.length ≤ i.val := by scalar_tac
    simp only [List.drop_eq_nil_of_le this, List.filter_nil, List.append_nil, List.map_nil,
      true_and]
    exact fun e he => Or.inl he
termination_by reports.length - i.val
decreasing_by all_goals assumption

theorem acc_prep_loop1_spec (rq qin : alloc.vec.Vec accumulation.ReadyEntry) (j : Usize)
    (hj : j.val ≤ rq.length) (hq : ∀ e ∈ rq.val, Bridge.Acc.ReadyInv e)
    (hfit : qin.length + (rq.length - j.val) ≤ Usize.max) :
    stf.acc_prep_loop1 rq qin j ⦃ w => w.val = qin.val ++ rq.val.drop j.val ⦄ := by
  unfold stf.acc_prep_loop1
  simp only []
  split
  · have hlt : j.val < rq.val.length := by scalar_tac
    step as ⟨e, he⟩
    step with clone_entry_spec e (he ▸ hq _ (List.getElem_mem hlt)) as ⟨e1, he1⟩
    step as ⟨q1, hq1⟩
    step as ⟨j1, hj1⟩
    have hdec : rq.length - j1.val < rq.length - j.val := by scalar_tac
    apply WP.spec_mono (acc_prep_loop1_spec rq q1 j1 (by scalar_tac) hq (by scalar_tac))
    intro w hw
    rw [hw, hq1, hj1, he1, he, List.drop_eq_getElem_cons hlt]
    simp
  · simp only [WP.spec_ok]
    have : rq.val.length ≤ j.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by rq.length - j.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem acc_prep_loop2_spec (ord rs : alloc.vec.Vec jam_codec.WorkReport) (k : Usize)
    (hk : k.val ≤ ord.length) (ho : ∀ w ∈ ord.val, ReportSorted w)
    (hfit : rs.length + (ord.length - k.val) ≤ Usize.max) :
    stf.acc_prep_loop2 ord rs k ⦃ w => w.val = rs.val ++ ord.val.drop k.val ⦄ := by
  unfold stf.acc_prep_loop2
  simp only []
  split
  · have hlt : k.val < ord.val.length := by scalar_tac
    step as ⟨e, he⟩
    step with clone_report_spec e (he ▸ ho _ (List.getElem_mem hlt)) as ⟨e1, he1⟩
    step as ⟨q1, hq1⟩
    step as ⟨k1, hk1⟩
    have hdec : ord.length - k1.val < ord.length - k.val := by scalar_tac
    apply WP.spec_mono (acc_prep_loop2_spec ord q1 k1 (by scalar_tac) ho (by scalar_tac))
    intro w hw
    rw [hw, hq1, hk1, he1, he, List.drop_eq_getElem_cons hlt]
    simp
  · simp only [WP.spec_ok]
    have : ord.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by ord.length - k.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem hcast_i128_u64 (x : U64) : (UScalar.hcast .I128 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have := x.hmax
  simp only [IScalarTy.numBits] at *
  rw [Int.bmod_def]
  have h1 : (x.val : Int) % ((2 ^ 128 : Nat) : Int) = x.val :=
    Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits] at this ⊢; omega)
  rw [h1]; split <;> (simp [UScalarTy.numBits] at this; omega)

theorem hcast_i128_u32 (x : U32) : (UScalar.hcast .I128 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have := x.hmax
  simp only [IScalarTy.numBits] at *
  rw [Int.bmod_def]
  have h1 : (x.val : Int) % ((2 ^ 128 : Nat) : Int) = x.val :=
    Int.emod_eq_of_lt (by omega) (by simp [UScalarTy.numBits] at this ⊢; omega)
  rw [h1]; split <;> (simp [UScalarTy.numBits] at this; omega)

theorem hcast_u128_i128 (x : I128) (h : 0 ≤ x.val) : (IScalar.hcast .U128 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  have := x.hmax
  simp only [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt h (by simp [IScalarTy.numBits] at this; omega)]

/-- The gas sum of an `always_acc` slice. -/
def gasSum (f : List (jam_collections.Entry U32 U64)) : Nat := (f.map (·.value.val)).sum

theorem acc_prep_loop3_spec (z : I128) (f : Slice (jam_collections.Entry U32 U64)) (l : Usize)
    (hl : l.val ≤ f.length) (hz : 0 ≤ z.val)
    (hfit : z.val + gasSum (f.val.drop l.val) < 2 ^ 127) :
    stf.acc_prep_loop3 z f l ⦃ w => w.val = z.val + gasSum (f.val.drop l.val) ⦄ := by
  unfold stf.acc_prep_loop3
  simp only []
  split
  · have hlt : l.val < f.val.length := by scalar_tac
    have hd : f.val.drop l.val = f.val[l.val] :: f.val.drop (l.val + 1) := List.drop_eq_getElem_cons hlt
    have hs : gasSum (f.val.drop l.val) = f.val[l.val].value.val + gasSum (f.val.drop (l.val + 1)) := by
      unfold gasSum; rw [hd, List.map_cons, List.sum_cons]
    step as ⟨e, he⟩
    step as ⟨i1, hi1⟩
    have hv : (i1.val : Int) = e.value.val := by rw [hi1, hcast_i128_u64]
    have hev : e.value.val = f.val[l.val].value.val := by rw [he]
    step as ⟨z1, hz1⟩
    step as ⟨l1, hl1⟩
    have hdec : f.length - l1.val < f.length - l.val := by scalar_tac
    apply WP.spec_mono (acc_prep_loop3_spec z1 f l1 (by scalar_tac) (by scalar_tac) (by
      rw [hl1]; scalar_tac))
    intro w hw
    rw [hw, hz1, hv, hl1, hev, hs]
    push_cast; ring
  · simp only [WP.spec_ok]
    have : f.val.length ≤ l.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, gasSum]
termination_by f.length - l.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem contains_foldl_union (l : List JAM.OctetSet) (s : JAM.OctetSet) (y : List UInt8) :
    (l.foldl (· ∪ ·) s).contains y = true ↔ s.contains y = true ∨ ∃ t ∈ l, t.contains y = true := by
  induction l generalizing s with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih, Std.ExtTreeSet.contains_union]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

/-- `union_all`'s vector is jam-lean's union of the accumulated history. -/
theorem hashSet_union_all (xs : List jam_codec.HashSet) (v : alloc.vec.Vec H32)
    (hv : ∀ y, y ∈ v.val ↔ ∃ x ∈ xs, y ∈ x.val) :
    hashSet v = (xs.map hashSet).foldl (· ∪ ·) ∅ := by
  apply octetSet_ext; intro y
  rw [hashSet_contains, contains_foldl_union]
  simp only [Std.ExtTreeSet.contains_empty, Bool.false_eq_true, false_or, List.mem_map,
    exists_exists_and_eq_and, hashSet_contains]
  constructor
  · rintro ⟨h, hm, rfl⟩
    obtain ⟨x, hx, hhx⟩ := (hv h).mp hm
    exact ⟨x, hx, h, hhx, rfl⟩
  · rintro ⟨x, hx, h, hhx, rfl⟩
    exact ⟨h, (hv h).mpr ⟨x, hx, hhx⟩, rfl⟩

/-- Strictly ascending `u32` keys number at most `2^32`, so an `always_acc` map's gas is below `2^96`. -/
theorem gasSum_lt (f : jam_collections.SortedMap U32 U64) (hf : MapInv u32Nat f) :
    gasSum f.val < 2 ^ 96 := by
  have hasc : (f.val.map (fun e => u32Nat e.key)).Pairwise (· < ·) :=
    by unfold MapInv at hf; exact hf.imp (fun h => Nat.compare_eq_lt.mp h)
  have hlen : (f.val.map (fun e => u32Nat e.key)).length ≤ 2 ^ 32 - 0 :=
    Refines.JamReports.length_le_of_pairwise_lt _ hasc 0 (2 ^ 32) (fun x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨Nat.zero_le _, by have := e.key.hmax; simp [u32Nat, UScalarTy.numBits] at this ⊢; omega⟩)
  rw [List.length_map] at hlen
  have hb : ∀ x ∈ f.val.map (·.value.val), x ≤ 2 ^ 64 - 1 := by
    intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    have := e.value.hmax; simp [UScalarTy.numBits] at this; omega
  have := List.sum_le_length_nsmul (f.val.map (·.value.val)) (2 ^ 64 - 1) hb
  simp only [List.length_map, smul_eq_mul] at this
  unfold gasSum
  calc _ ≤ f.val.length * (2 ^ 64 - 1) := this
    _ ≤ 2 ^ 32 * (2 ^ 64 - 1) := Nat.mul_le_mul_right _ (by omega)
    _ < 2 ^ 96 := by decide

theorem flatRange_total (qs : List (alloc.vec.Vec accumulation.ReadyEntry)) (mm : Nat)
    (h : mm ≤ qs.length) :
    (flatRange qs mm qs.length).length + (flatRange qs 0 mm).length = (qs.map (·.val.length)).sum := by
  unfold flatRange
  rw [List.take_of_length_le (by simp), List.drop_zero, Nat.sub_zero, List.length_flatMap,
    List.length_flatMap, Nat.add_comm, ← List.sum_append, ← List.map_append, List.take_append_drop]

theorem flatRange_drop (qs : List (alloc.vec.Vec accumulation.ReadyEntry)) (m mm : Nat)
    (h : mm = min m qs.length) :
    (flatRange qs mm qs.length).map Bridge.Acc.readyEntryOf =
      ((qs.map (fun q => q.val.map Bridge.Acc.readyEntryOf)).drop m).flatten := by
  unfold flatRange
  rw [List.take_of_length_le (by simp), List.map_flatMap, ← List.map_drop, ← List.flatMap_def]
  rcases Nat.le_total m qs.length with hm | hm
  · rw [h, Nat.min_eq_left hm]
  · rw [h, Nat.min_eq_right hm, List.drop_of_length_le hm, List.drop_of_length_le (le_refl _)]

theorem flatRange_take (qs : List (alloc.vec.Vec accumulation.ReadyEntry)) (m mm : Nat)
    (h : mm = min m qs.length) :
    (flatRange qs 0 mm).map Bridge.Acc.readyEntryOf =
      ((qs.map (fun q => q.val.map Bridge.Acc.readyEntryOf)).take m).flatten := by
  unfold flatRange
  rw [List.drop_zero, Nat.sub_zero, List.map_flatMap, ← List.map_take, ← List.flatMap_def]
  rcases Nat.le_total m qs.length with hm | hm
  · rw [h, Nat.min_eq_left hm]
  · rw [h, Nat.min_eq_right hm, List.take_of_length_le hm, List.take_of_length_le (le_refl _)]

/-- jam-lean's $\mathbf{R}^Q$ (the `let rQ` of `JAM.accumulate`). -/
def jRQ (A : JAM.AccState) (R : List JAM.WorkReport) : List JAM.ReadyEntry :=
  JAM.editQueue ((R.filter fun r => !(r.context.prerequisites.isEmpty ∧ r.segmentRootLookup.isEmpty)).map
    JAM.deps) (A.accumulated.foldl .union ∅)

/-- The ready queue's entries in all. -/
def readyLen (pre : accumulation.AccState) : Nat := (pre.ready.val.map (·.val.length)).sum

/-- **Physical capacity** for the setup: the accumulated history, the ready queue, the reports and each
    report's dependencies fit vectors. -/
def PrepCap (pre : accumulation.AccState) (reports : Slice jam_codec.WorkReport) : Prop :=
  totalLen pre.accumulated.val + 1 ≤ Usize.max ∧ (∀ r ∈ reports.val, depLen r + 1 ≤ Usize.max) ∧
    readyLen pre + 2 * reports.length + 2 < Usize.max

theorem acc_prep_spec (params : jam_work.Params) (pre : accumulation.AccState) (slot : U32)
    (reports : Slice jam_codec.WorkReport) (hpre : Bridge.Acc.AccStateInv pre)
    (hrep : ∀ r ∈ reports.val, ReportSorted r) (hcap : PrepCap pre reports) :
    stf.acc_prep params pre slot reports ⦃ x =>
      Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
          (reports.val.map workReport) = (x.1.val.map workReport, x.2.2.1.val.toNat, x.2.2.2.val) ∧
      0 ≤ x.2.2.1.val ∧
      x.2.1.val.map Bridge.Acc.readyEntryOf = jRQ (Bridge.Acc.accStateOf pre) (reports.val.map workReport) ∧
      (∀ w ∈ x.1.val, ReportSorted w) ∧ (∀ e ∈ x.2.1.val, Bridge.Acc.ReadyInv e) ∧
      x.1.val.length ≤ readyLen pre + 2 * reports.length ⦄ := by
  obtain ⟨hc1, hc2, hc3⟩ := hcap
  unfold stf.acc_prep
  apply WP.spec_bind (Pₘ := fun m : U32 => m.val = slot.val % params.epoch_len.val)
  · split
    · rename_i h0
      simp only [WP.spec_ok]
      have : params.epoch_len.val = 0 := by rw [h0]; rfl
      rw [this, Nat.mod_zero]
    · step as ⟨m, hm⟩
      exact hm
  intro m hm
  step with union_all_spec (alloc.vec.Vec.deref pre.accumulated)
    (by simpa [alloc.vec.Vec.deref] using hc1) as ⟨aa, haa1, haa2⟩
  have haaJ : hashSet aa = (Bridge.Acc.accStateOf pre).accumulated.foldl .union ∅ :=
    hashSet_union_all pre.accumulated.val aa (by simpa [alloc.vec.Vec.deref] using haa2)
  step with acc_prep_loop0_spec reports (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize (by simp)
    hrep hc2 (by simp; scalar_tac) as ⟨rb, wd, hrb, hwd, hwdi⟩
  have hnew1 : (alloc.vec.Vec.new jam_codec.WorkReport).val = [] := rfl
  have hnew2 : (alloc.vec.Vec.new accumulation.ReadyEntry).val = [] := rfl
  rw [hnew1, List.nil_append, List.drop_zero] at hrb
  rw [hnew2, List.map_nil, List.nil_append, List.drop_zero] at hwd
  have hwdi' : ∀ e ∈ wd.val, Bridge.Acc.ReadyInv e := fun e he =>
    (hwdi e he).resolve_left (by rw [hnew2]; simp)
  have hdw : (alloc.vec.Vec.deref wd).val = wd.val := by simp [alloc.vec.Vec.deref]
  step with edit_queue_spec (alloc.vec.Vec.deref wd) aa (by rw [hdw]; exact hwdi')
    as ⟨rq, hrq1, hrq2⟩
  -- R^Q is jam-lean's
  have hpred : ∀ r : jam_codec.WorkReport,
      (!decide ((workReport r).context.prerequisites.isEmpty ∧ (workReport r).segmentRootLookup.isEmpty)) =
        !nd r := by
    intro r; rw [noDeps_bridge]; rfl
  have hrqJ : rq.val.map Bridge.Acc.readyEntryOf =
      jRQ (Bridge.Acc.accStateOf pre) (reports.val.map workReport) := by
    rw [hrq1, haaJ, jRQ, hdw, hwd, List.filter_map, List.map_map]
    congr 2
    apply List.filter_congr; intro r _
    simp only [Function.comp_apply]
    exact (hpred r).symm
  have hreadyI : ∀ q ∈ pre.ready.val, ∀ e ∈ q.val, Bridge.Acc.ReadyInv e := hpre.1
  have hdr : (alloc.vec.Vec.deref pre.ready).val = pre.ready.val := by simp [alloc.vec.Vec.deref]
  -- mm = min m |ω|
  step as ⟨i, hi⟩
  apply WP.spec_bind (Pₘ := fun mm : Usize => mm.val = min m.val pre.ready.length)
  have hiv : i.val = m.val := by rw [hi, Refines.JamReports.cast_usize_u32]
  · split
    · rename_i h
      simp only [WP.spec_ok, Refines.JamReports.cast_usize_u32]
      have : i.val < pre.ready.length := by scalar_tac
      omega
    · rename_i h
      simp only [WP.spec_ok]
      have : ¬ i.val < pre.ready.length := by scalar_tac
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length] at *; omega
  intro mm hmm
  have hlenR : (alloc.vec.Vec.deref pre.ready).length = pre.ready.length := by
    simp [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
  have hmmle : mm.val ≤ pre.ready.val.length := by rw [hmm]; simp [alloc.vec.Vec.length]
  have htot := flatRange_total pre.ready.val mm.val hmmle
  have hlenv : pre.ready.len.val = pre.ready.val.length := by simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  step with push_flat_outer_spec (alloc.vec.Vec.new _) (alloc.vec.Vec.deref pre.ready) pre.ready.len mm
    (by scalar_tac) (by scalar_tac) (by rw [hdr]; exact hreadyI)
    (by rw [hdr, hlenv]; simp [alloc.vec.Vec.length]; unfold readyLen at hc3; scalar_tac) as ⟨q0, hq0⟩
  rw [hdr, hlenv, hnew2, List.nil_append] at hq0
  step with push_flat_outer_spec q0 (alloc.vec.Vec.deref pre.ready) mm 0#usize
    (by simp) (by scalar_tac) (by rw [hdr]; exact hreadyI)
    (by rw [hdr]; simp [alloc.vec.Vec.length, hq0]; unfold readyLen at hc3; scalar_tac) as ⟨q1, hq1⟩
  rw [hdr, hq0] at hq1
  have hrql : rq.val.length ≤ reports.val.length := by
    have h1 := congrArg List.length hrq1
    rw [List.length_map, Spec.Acc.editQueue_eq, List.length_map, hdw] at h1
    have h2 := congrArg List.length hwd
    rw [List.length_map, List.length_map] at h2
    have h3 := List.length_filter_le (fun r => !nd r) reports.val
    have h4 : rq.val.length ≤ (wd.val.map Bridge.Acc.readyEntryOf).length :=
      h1 ▸ List.length_filter_le _ _
    rw [List.length_map] at h4
    omega
  have hrbl : rb.val.length ≤ reports.val.length := by rw [hrb]; exact List.length_filter_le _ _
  step with acc_prep_loop1_spec rq q1 0#usize (by simp) hrq2
    (by simp only [alloc.vec.Vec.length, hq1, List.length_append]; unfold readyLen at hc3
        simp [Slice.length] at hc3; scalar_tac) as ⟨q2, hq2⟩
  rw [hq1, List.drop_zero] at hq2
  have hdrb : (alloc.vec.Vec.deref rb).val = rb.val := by simp [alloc.vec.Vec.deref]
  step with pkgs_spec (alloc.vec.Vec.deref rb) (by simp [Slice.length, hdrb]; scalar_tac) as ⟨hs, hhs1, hhs2⟩
  have hhsJ : hashSet hs = JAM.pkgs (rb.val.map workReport) :=
    hashSet_pkgs rb.val hs (by simpa [hdrb] using hhs2)
  have hq2I : ∀ e ∈ q2.val, Bridge.Acc.ReadyInv e := by
    intro e he
    rw [hq2] at he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · unfold flatRange at he; obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      exact hreadyI q (List.mem_of_mem_drop (List.mem_of_mem_take hq)) e he
    · unfold flatRange at he; obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      exact hreadyI q (List.mem_of_mem_drop (List.mem_of_mem_take hq)) e he
    · exact hrq2 e he
  have hdq2 : (alloc.vec.Vec.deref q2).val = q2.val := by simp [alloc.vec.Vec.deref]
  step with edit_queue_spec (alloc.vec.Vec.deref q2) hs (by rw [hdq2]; exact hq2I) as ⟨q, hq1', hq2'⟩
  have hdq : (alloc.vec.Vec.deref q).val = q.val := by simp [alloc.vec.Vec.deref]
  have hql : q.val.length ≤ q2.val.length := by
    have h1 := congrArg List.length hq1'
    rw [List.length_map, Spec.Acc.editQueue_eq, List.length_map, hdq2] at h1
    have h4 : q.val.length ≤ (q2.val.map Bridge.Acc.readyEntryOf).length := h1 ▸ List.length_filter_le _ _
    rwa [List.length_map] at h4
  have hq2l : q2.val.length ≤ readyLen pre + reports.val.length := by
    rw [hq2]; simp only [List.length_append]; unfold readyLen; omega
  step with ready_order_spec (q.val.length + 1) (alloc.vec.Vec.deref q)
    (by simp [Slice.length, hdq]) (by rw [hdq]; exact hq2') (by simp [Slice.length, hdq]; scalar_tac)
    as ⟨ord, hord1, hord2, hord3⟩
  have hrbI : ∀ w ∈ rb.val, ReportSorted w := by
    intro w hw; rw [hrb] at hw; exact hrep w (List.mem_of_mem_filter hw)
  step with acc_prep_loop2_spec ord rb 0#usize (by simp) hord2
    (by simp [alloc.vec.Vec.length, Slice.length] at hord3 ⊢; scalar_tac) as ⟨rs, hrs⟩
  rw [List.drop_zero] at hrs
  simp only [jam_collections.SortedMap.as_slice, bind_ok]
  have hf : MapInv u32Nat pre.pstate.always_acc := hpre.2.2.2
  have hda : (alloc.vec.Vec.deref pre.pstate.always_acc).val = pre.pstate.always_acc.val := by
    simp [alloc.vec.Vec.deref]
  have hgs := gasSum_lt pre.pstate.always_acc hf
  step with acc_prep_loop3_spec 0#i128 (alloc.vec.Vec.deref pre.pstate.always_acc) 0#usize (by simp)
    (by simp) (by
      have h0 : ((0#usize : Usize).val) = 0 := by simp
      rw [show (0#i128 : I128).val = 0 from rfl, hda, h0, List.drop_zero]; omega) as ⟨z, hz⟩
  simp only [hda, List.drop_zero, zero_add] at hz
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi1v : i1.val = (params.report_acc_gas.val : Int) := by rw [hi1, hcast_i128_u64]
  have hi2v : i2.val = (params.core_count.val : Int) := by rw [hi2, hcast_i128_u32]
  have hr64 := params.report_acc_gas.hmax
  have hc32 := params.core_count.hmax
  simp only [UScalarTy.numBits] at hr64 hc32
  have hprod : params.report_acc_gas.val * params.core_count.val < 2 ^ 96 := by
    calc _ ≤ (2 ^ 64 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by simp at hr64; omega) (by simp at hc32; omega)
      _ < 2 ^ 96 := by decide
  step as ⟨i3, hi3⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hbv : b.val = (params.block_acc_gas.val : Int) := by rw [hb, hcast_i128_u64]
  have hav : a.val = (params.report_acc_gas.val * params.core_count.val : Nat) +
      (gasSum pre.pstate.always_acc.val : Nat) := by
    rw [ha, hi3, hi1v, hi2v, hz]; push_cast; ring
  apply WP.spec_bind (Pₘ := fun g : I128 => g.val = max b.val a.val)
  · split
    · rename_i h; simp only [WP.spec_ok]; have : a.val ≤ b.val := by scalar_tac
      omega
    · rename_i h; simp only [WP.spec_ok]; have : ¬ a.val ≤ b.val := by scalar_tac
      omega
  intro g hg
  have hg0 : 0 ≤ g.val := by rw [hg, hbv]; omega
  have hb64 := params.block_acc_gas.hmax
  simp only [UScalarTy.numBits] at hb64
  have hglt : g.val < 2 ^ 97 := by
    rw [hg, hav, hbv]; simp at hb64; omega
  step as ⟨i5, hi5⟩
  simp only [stf.GAS_T]
  step as ⟨i6, hi6⟩
  have hi6v : i6.val = ((g.val.toNat / 575 : Nat) : Int) := by
    rw [hi6, Int.tdiv_eq_ediv_of_nonneg hg0]; omega
  step as ⟨i7, hi7⟩
  have hi7v : i7.val = g.val.toNat / 575 := by
    rw [hi7, hcast_u128_i128 _ (by rw [hi6v]; omega), hi6v]; simp only [Int.toNat_natCast]
  have hrsl : rs.val.length ≤ readyLen pre + 2 * reports.val.length := by
    rw [hrs, List.length_append]; simp [alloc.vec.Vec.length, Slice.length, hdq] at hord3; omega
  have hi5v : i5.val = rs.val.length := by
    rw [hi5, Refines.JamReports.cast_u128_usize]; simp [alloc.vec.Vec.len, alloc.vec.Vec.length]
  have hus := Refines.JamReports.usize_max_le
  have hsum1 : i5.val + i7.val + 2 < 2 ^ 128 := by
    rw [hi5v, hi7v]
    have : g.val.toNat < 2 ^ 97 := by omega
    have : rs.val.length < 2 ^ 64 := by simp [Slice.length] at hc3; omega
    omega
  step as ⟨i8, hi8⟩
  step as ⟨rounds, hrounds⟩
  refine ⟨?_, hg0, hrqJ, ?_, hrq2, by simpa [Slice.length] using hrsl⟩
  · -- R^! and the ordered queue
    have hrbJ : rb.val.map workReport = (reports.val.map workReport).filter
        (fun r => decide (r.context.prerequisites.isEmpty ∧ r.segmentRootLookup.isEmpty)) := by
      rw [hrb, List.filter_map]
      have : (fun r => decide ((workReport r).context.prerequisites.isEmpty ∧
          (workReport r).segmentRootLookup.isEmpty)) = nd := by
        funext r; rw [noDeps_bridge]; rfl
      simp only [Function.comp_def, this]
    have hq2J : q2.val.map Bridge.Acc.readyEntryOf =
        ((Bridge.Acc.accStateOf pre).ready.drop (slot.val % (Bridge.Work.paramsOf params).epochLen)).flatten ++
        ((Bridge.Acc.accStateOf pre).ready.take (slot.val % (Bridge.Work.paramsOf params).epochLen)).flatten ++
        jRQ (Bridge.Acc.accStateOf pre) (reports.val.map workReport) := by
      have hmm' : mm.val = min (slot.val % params.epoch_len.val) pre.ready.val.length := by
        rw [hmm, hm]
      rw [hq2, List.map_append, List.map_append, flatRange_drop _ _ _ hmm', flatRange_take _ _ _ hmm', hrqJ]
      rfl
    have hrsJ : rs.val.map workReport = (Spec.Acc.accPrep (Bridge.Work.paramsOf params)
        (Bridge.Acc.accStateOf pre) slot.val (reports.val.map workReport)).1 := by
      rw [hrs, List.map_append, hrbJ, hord1, hdq, hq1', hdq2, hq2J, hhsJ, hrbJ]
      rfl
    have hgJ : g.val.toNat = (Spec.Acc.accPrep (Bridge.Work.paramsOf params)
        (Bridge.Acc.accStateOf pre) slot.val (reports.val.map workReport)).2.1 := by
      show _ = max params.block_acc_gas.val (params.report_acc_gas.val * params.core_count.val +
        (sortedMap u32Nat (·.val) pre.pstate.always_acc).values.sum)
      rw [Refines.JamAccumulate.SeqR.values_sortedMap _ hf, hg, hav, hbv]
      unfold gasSum; omega
    have hrJ : rounds.val = (Spec.Acc.accPrep (Bridge.Work.paramsOf params)
        (Bridge.Acc.accStateOf pre) slot.val (reports.val.map workReport)).2.2 := by
      show _ = (Spec.Acc.accPrep (Bridge.Work.paramsOf params)
        (Bridge.Acc.accStateOf pre) slot.val (reports.val.map workReport)).1.length +
        (Spec.Acc.accPrep (Bridge.Work.paramsOf params)
        (Bridge.Acc.accStateOf pre) slot.val (reports.val.map workReport)).2.1 / JAM.Constants.CgasT + 2
      rw [← hrsJ, ← hgJ, List.length_map, hrounds, hi8, hi5v, hi7v]
      rfl
    rw [hrsJ, hgJ, hrJ]
  · intro w hw; rw [hrs] at hw
    rcases List.mem_append.mp hw with h | h
    · exact hrbI w h
    · exact hord2 w h

/-! ## The statistics $\mathbf{S}$ -/

/-- The services of a report's digests. -/
def digSvcs (w : jam_codec.WorkReport) : List U32 := w.digests.val.map (·.service)

theorem acc_stats_loop0_loop0_spec (svcs : alloc.vec.Vec U32) (ds : alloc.vec.Vec jam_codec.WorkDigest)
    (j : Usize) (hj : j.val ≤ ds.length) (hs : AscN svcs.val)
    (hfit : svcs.length + (ds.length - j.val) < Usize.max) :
    stf.acc_stats_loop0_loop0 svcs ds j ⦃ w => AscN w.val ∧
      (∀ y, y ∈ w.val ↔ y ∈ svcs.val ∨ y ∈ (ds.val.drop j.val).map (·.service)) ∧
      w.length ≤ svcs.length + (ds.length - j.val) ⦄ := by
  unfold stf.acc_stats_loop0_loop0
  simp only []
  split
  · have hlt : j.val < ds.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step with insert_u32_spec svcs d.service hs (by scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨j1, hj1⟩
    have hdec : ds.length - j1.val < ds.length - j.val := by scalar_tac
    apply WP.spec_mono (acc_stats_loop0_loop0_spec v1 ds j1 (by scalar_tac) ha1 (by scalar_tac))
    rintro w ⟨haw, hmw, hlw⟩
    refine ⟨haw, fun y => ?_, by scalar_tac⟩
    rw [hmw, hm1, hj1, List.drop_eq_getElem_cons hlt, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    have : ds.val.length ≤ j.val := by scalar_tac
    exact ⟨hs, fun y => by simp [List.drop_eq_nil_of_le this], by scalar_tac⟩
termination_by ds.length - j.val
decreasing_by all_goals first | assumption | scalar_decr_tac

/-- The digests of some reports, in all. -/
def digCount (rs : List jam_codec.WorkReport) : Nat := (rs.map (·.digests.val.length)).sum

theorem acc_stats_loop0_spec (acc : Slice jam_codec.WorkReport) (svcs : alloc.vec.Vec U32) (i : Usize)
    (hi : i.val ≤ acc.length) (hs : AscN svcs.val)
    (hfit : svcs.length + digCount (acc.val.drop i.val) < Usize.max) :
    stf.acc_stats_loop0 acc svcs i ⦃ w => AscN w.val ∧
      (∀ y, y ∈ w.val ↔ y ∈ svcs.val ∨ y ∈ (acc.val.drop i.val).flatMap digSvcs) ∧
      w.length ≤ svcs.length + digCount (acc.val.drop i.val) ⦄ := by
  unfold stf.acc_stats_loop0
  simp only []
  split
  · have hlt : i.val < acc.val.length := by scalar_tac
    have hd : acc.val.drop i.val = acc.val[i.val] :: acc.val.drop (i.val + 1) := List.drop_eq_getElem_cons hlt
    have hc : digCount (acc.val.drop i.val) = acc.val[i.val].digests.val.length +
        digCount (acc.val.drop (i.val + 1)) := by
      unfold digCount; rw [hd, List.map_cons, List.sum_cons]
    step as ⟨w0, hw0⟩
    step with acc_stats_loop0_loop0_spec svcs w0.digests 0#usize (by simp) hs
      (by rw [hw0]; simp [alloc.vec.Vec.length]; scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨i2, hi2⟩
    have hdec : acc.length - i2.val < acc.length - i.val := by scalar_tac
    have hl1' : v1.length ≤ svcs.length + acc.val[i.val].digests.val.length := by
      rw [hw0] at hl1; simpa [alloc.vec.Vec.length] using hl1
    apply WP.spec_mono (acc_stats_loop0_spec acc v1 i2 (by scalar_tac) ha1 (by rw [hi2]; scalar_tac))
    rintro w ⟨haw, hmw, hlw⟩
    refine ⟨haw, fun y => ?_, by rw [hi2] at hlw; scalar_tac⟩
    rw [hmw, hm1, hi2, hd, ← hw0]
    simp only [List.drop_zero, List.flatMap_cons, List.mem_append, digSvcs]
    tauto
  · simp only [WP.spec_ok]
    have : acc.val.length ≤ i.val := by scalar_tac
    exact ⟨hs, fun y => by simp [List.drop_eq_nil_of_le this], by scalar_tac⟩
termination_by acc.length - i.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem acc_stats_loop1_spec (t : Slice jam_work.DeferredTransfer) (svcs : alloc.vec.Vec U32) (k : Usize)
    (hk : k.val ≤ t.length) (hs : AscN svcs.val) (hfit : svcs.length + (t.length - k.val) < Usize.max) :
    stf.acc_stats_loop1 t svcs k ⦃ w => AscN w.val ∧
      (∀ y, y ∈ w.val ↔ y ∈ svcs.val ∨ y ∈ (t.val.drop k.val).map (·.dest)) ∧
      w.length ≤ svcs.length + (t.length - k.val) ⦄ := by
  unfold stf.acc_stats_loop1
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step with insert_u32_spec svcs d.dest hs (by scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨k1, hk1⟩
    have hdec : t.length - k1.val < t.length - k.val := by scalar_tac
    apply WP.spec_mono (acc_stats_loop1_spec t v1 k1 (by scalar_tac) ha1 (by scalar_tac))
    rintro w ⟨haw, hmw, hlw⟩
    refine ⟨haw, fun y => ?_, by scalar_tac⟩
    rw [hmw, hm1, hk1, List.drop_eq_getElem_cons hlt, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    have : t.val.length ≤ k.val := by scalar_tac
    exact ⟨hs, fun y => by simp [List.drop_eq_nil_of_le this], by scalar_tac⟩
termination_by t.length - k.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem acc_stats_loop2_spec (u : Slice (U32 × U64)) (svcs : alloc.vec.Vec U32) (l : Usize)
    (hl : l.val ≤ u.length) (hs : AscN svcs.val) (hfit : svcs.length + (u.length - l.val) < Usize.max) :
    stf.acc_stats_loop2 u svcs l ⦃ w => AscN w.val ∧
      (∀ y, y ∈ w.val ↔ y ∈ svcs.val ∨ y ∈ (u.val.drop l.val).map (·.1)) ∧
      w.length ≤ svcs.length + (u.length - l.val) ⦄ := by
  unfold stf.acc_stats_loop2
  simp only []
  split
  · have hlt : l.val < u.val.length := by scalar_tac
    step as ⟨d1, d2, hd⟩
    step with insert_u32_spec svcs d1 hs (by scalar_tac) as ⟨v1, ha1, hm1, hl1⟩
    step as ⟨l1, hl1'⟩
    have hdec : u.length - l1.val < u.length - l.val := by scalar_tac
    apply WP.spec_mono (acc_stats_loop2_spec u v1 l1 (by scalar_tac) ha1 (by scalar_tac))
    rintro w ⟨haw, hmw, hlw⟩
    refine ⟨haw, fun y => ?_, by scalar_tac⟩
    rw [hmw, hm1, hl1', List.drop_eq_getElem_cons hlt, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · simp only [WP.spec_ok]
    have : u.val.length ≤ l.val := by scalar_tac
    exact ⟨hs, fun y => by simp [List.drop_eq_nil_of_le this], by scalar_tac⟩
termination_by u.length - l.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem acc_stats_cnt_dig_spec (sv : U32) (n : U64) (ds : alloc.vec.Vec jam_codec.WorkDigest) (b : Usize)
    (hb : b.val ≤ ds.length) (hfit : n.val + (ds.length - b.val) < 2 ^ 64) :
    stf.acc_stats_loop3_loop0_loop0 sv n ds b ⦃ r =>
      r.val = n.val + ((ds.val.drop b.val).filter (fun d => d.service = sv)).length ⦄ := by
  unfold stf.acc_stats_loop3_loop0_loop0
  simp only []
  split
  · have hlt : b.val < ds.val.length := by scalar_tac
    have hd : ds.val.drop b.val = ds.val[b.val] :: ds.val.drop (b.val + 1) := List.drop_eq_getElem_cons hlt
    step as ⟨d, hdd⟩
    apply WP.spec_bind (Pₘ := fun n1 : U64 => n1.val = n.val + if d.service = sv then 1 else 0)
    · split
      · step as ⟨n1, hn1⟩; rename_i h; simp [h, hn1]
      · rename_i h; simp [h]
    intro n1 hn1
    step as ⟨b1, hb1⟩
    have hdec : ds.length - b1.val < ds.length - b.val := by scalar_tac
    apply WP.spec_mono (acc_stats_cnt_dig_spec sv n1 ds b1 (by scalar_tac) (by
      rw [hn1, hb1]; split <;> scalar_tac))
    intro r hr
    rw [hr, hn1, hb1, hd, ← hdd, List.filter_cons]
    split <;> simp_all <;> omega
  · simp only [WP.spec_ok]
    have : ds.val.length ≤ b.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by ds.length - b.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem acc_stats_cnt_rep_spec (acc : Slice jam_codec.WorkReport) (sv : U32) (n : U64) (a : Usize)
    (ha : a.val ≤ acc.length) (hfit : n.val + digCount (acc.val.drop a.val) < 2 ^ 64) :
    stf.acc_stats_loop3_loop0 acc sv n a ⦃ r =>
      r.val = n.val + (((acc.val.drop a.val).flatMap (·.digests.val)).filter (fun d => d.service = sv)).length ⦄ := by
  unfold stf.acc_stats_loop3_loop0
  simp only []
  split
  · have hlt : a.val < acc.val.length := by scalar_tac
    have hd : acc.val.drop a.val = acc.val[a.val] :: acc.val.drop (a.val + 1) := List.drop_eq_getElem_cons hlt
    have hc : digCount (acc.val.drop a.val) = acc.val[a.val].digests.val.length +
        digCount (acc.val.drop (a.val + 1)) := by
      unfold digCount; rw [hd, List.map_cons, List.sum_cons]
    step as ⟨w, hw⟩
    step with acc_stats_cnt_dig_spec sv n w.digests 0#usize (by simp)
      (by rw [hw]; simp [alloc.vec.Vec.length]; omega) as ⟨n1, hn1⟩
    have hf1 := List.length_filter_le (fun d : jam_codec.WorkDigest => decide (d.service = sv)) w.digests.val
    step as ⟨a1, ha1⟩
    have hdec : acc.length - a1.val < acc.length - a.val := by scalar_tac
    apply WP.spec_mono (acc_stats_cnt_rep_spec acc sv n1 a1 (by scalar_tac) (by
      rw [hn1, ha1]; simp only [List.drop_zero]; rw [hw] at hf1 ⊢; omega))
    intro r hr
    rw [hr, hn1, ha1, hd, ← hw]
    simp only [List.drop_zero, List.flatMap_cons, List.filter_append, List.length_append]
    omega
  · simp only [WP.spec_ok]
    have : acc.val.length ≤ a.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by acc.length - a.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem acc_stats_cnt_xfer_spec (t : Slice jam_work.DeferredTransfer) (sv : U32) (tt : U64) (c : Usize)
    (hc : c.val ≤ t.length) (hfit : tt.val + (t.length - c.val) < 2 ^ 64) :
    stf.acc_stats_loop3_loop1 t sv tt c ⦃ r =>
      r.val = tt.val + ((t.val.drop c.val).filter (fun d => d.dest = sv)).length ⦄ := by
  unfold stf.acc_stats_loop3_loop1
  simp only []
  split
  · have hlt : c.val < t.val.length := by scalar_tac
    have hd : t.val.drop c.val = t.val[c.val] :: t.val.drop (c.val + 1) := List.drop_eq_getElem_cons hlt
    step as ⟨d, hdd⟩
    apply WP.spec_bind (Pₘ := fun n1 : U64 => n1.val = tt.val + if d.dest = sv then 1 else 0)
    · split
      · step as ⟨n1, hn1⟩; rename_i h; simp [h, hn1]
      · rename_i h; simp [h]
    intro n1 hn1
    step as ⟨c1, hc1⟩
    have hdec : t.length - c1.val < t.length - c.val := by scalar_tac
    apply WP.spec_mono (acc_stats_cnt_xfer_spec t sv n1 c1 (by scalar_tac) (by
      rw [hn1, hc1]; split <;> scalar_tac))
    intro r hr
    rw [hr, hn1, hc1, hd, ← hdd, List.filter_cons]
    split <;> simp_all <;> omega
  · simp only [WP.spec_ok]
    have : t.val.length ≤ c.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by t.length - c.val
decreasing_by all_goals first | assumption | scalar_decr_tac

/-- The gas of the uses of service `sv`. -/
def gasOf (u : List (U32 × U64)) (sv : U32) : Nat := ((u.filter (fun p => p.1 = sv)).map (·.2.val)).sum

theorem gasOf_le (u : List (U32 × U64)) (sv : U32) : gasOf u sv ≤ u.length * (2 ^ 64 - 1) := by
  unfold gasOf
  have hb : ∀ x ∈ (u.filter (fun p => p.1 = sv)).map (·.2.val), x ≤ 2 ^ 64 - 1 := by
    intro x hx; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    have := p.2.hmax; simp [UScalarTy.numBits] at this; omega
  have := List.sum_le_length_nsmul _ _ hb
  simp only [List.length_map, smul_eq_mul] at this
  exact Nat.le_trans this (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

theorem acc_stats_gas_spec (u : Slice (U32 × U64)) (sv : U32) (gg : U128) (d : Usize)
    (hd : d.val ≤ u.length) (hfit : gg.val + gasOf (u.val.drop d.val) sv < 2 ^ 128) :
    stf.acc_stats_loop3_loop2 u sv gg d ⦃ r => r.val = gg.val + gasOf (u.val.drop d.val) sv ⦄ := by
  unfold stf.acc_stats_loop3_loop2
  simp only []
  split
  · have hlt : d.val < u.val.length := by scalar_tac
    have hdr : u.val.drop d.val = u.val[d.val] :: u.val.drop (d.val + 1) := List.drop_eq_getElem_cons hlt
    step as ⟨p1, p2, hp⟩
    have hg : gasOf (u.val.drop d.val) sv = (if p1 = sv then p2.val else 0) + gasOf (u.val.drop (d.val + 1)) sv := by
      unfold gasOf; rw [hdr, ← hp, List.filter_cons]
      by_cases h : p1 = sv
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    apply WP.spec_bind (Pₘ := fun g1 : U128 => g1.val = gg.val + if p1 = sv then p2.val else 0)
    · split
      · rename_i h
        step as ⟨i3, hi3⟩
        step as ⟨g1, hg1⟩
        rw [hg1, hi3, Refines.JamReports.cast_u128_u64]
      · rename_i h; simp [h]
    intro g1 hg1
    step as ⟨d1, hd1⟩
    have hdec : u.length - d1.val < u.length - d.val := by scalar_tac
    apply WP.spec_mono (acc_stats_gas_spec u sv g1 d1 (by scalar_tac) (by rw [hg1, hd1]; omega))
    intro r hr
    rw [hr, hg1, hd1, hg]; omega
  · simp only [WP.spec_ok]
    have : u.val.length ≤ d.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, gasOf]
termination_by u.length - d.val
decreasing_by all_goals first | assumption | scalar_decr_tac

/-- $N(s)$, $T(s)$, $G(s)$ on the Rust values. -/
def cntN (acc : List jam_codec.WorkReport) (sv : U32) : Nat :=
  ((acc.flatMap (·.digests.val)).filter (fun d => d.service = sv)).length
def cntT (t : List jam_work.DeferredTransfer) (sv : U32) : Nat := (t.filter (fun d => d.dest = sv)).length

/-- One service's statistics entry, or none if all zero. -/
def entryFor (acc : List jam_codec.WorkReport) (t : List jam_work.DeferredTransfer) (u : List (U32 × U64))
    (sv : U32) : Option (Nat × JAM.AccStat) :=
  if cntN acc sv = 0 ∧ cntT t sv = 0 ∧ gasOf u sv = 0 then none
  else some (sv.val, (cntN acc sv, cntT t sv, gasOf u sv))

/-- The counts fit `AccStat`'s widths for every service with a nonzero entry. -/
def StatsFitR (acc : List jam_codec.WorkReport) (t : List jam_work.DeferredTransfer) (u : List (U32 × U64))
    (svcs : List U32) : Prop :=
  ∀ sv ∈ svcs, entryFor acc t u sv ≠ none → cntN acc sv < 2 ^ 32 ∧ cntT t sv < 2 ^ 32 ∧ gasOf u sv < 2 ^ 64

theorem acc_stats_loop3_spec (acc : Slice jam_codec.WorkReport) (t : Slice jam_work.DeferredTransfer)
    (u : Slice (U32 × U64)) (svcs : alloc.vec.Vec U32) (out : alloc.vec.Vec (U32 × accumulation.AccStat))
    (x : Usize) (hx : x.val ≤ svcs.length)
    (hcap : digCount acc.val + t.length + u.length < 2 ^ 64)
    (hfitS : StatsFitR acc.val t.val u.val svcs.val)
    (hfit : out.length + (svcs.length - x.val) < Usize.max) :
    stf.acc_stats_loop3 acc t u svcs out x ⦃ w =>
      w.val.map Bridge.Acc.statEntryOf = out.val.map Bridge.Acc.statEntryOf ++
        (svcs.val.drop x.val).filterMap (entryFor acc.val t.val u.val) ⦄ := by
  unfold stf.acc_stats_loop3
  simp only []
  split
  · have hlt : x.val < svcs.val.length := by scalar_tac
    have hd : svcs.val.drop x.val = svcs.val[x.val] :: svcs.val.drop (x.val + 1) :=
      List.drop_eq_getElem_cons hlt
    step as ⟨sv, hsv⟩
    have hsvm : sv ∈ svcs.val := hsv ▸ List.getElem_mem hlt
    have hdc : (acc.val.flatMap (·.digests.val)).length = digCount acc.val := by
      unfold digCount; rw [List.length_flatMap]
    step with acc_stats_cnt_rep_spec acc sv 0#u64 0#usize (by simp) (by simp; unfold digCount at hcap ⊢; omega)
      as ⟨n, hn⟩
    step with acc_stats_cnt_xfer_spec t sv 0#u64 0#usize (by simp) (by simp; scalar_tac) as ⟨tt, htt⟩
    have hgle := gasOf_le u.val sv
    have hul : u.val.length < 2 ^ 64 := by scalar_tac
    have hglt : gasOf u.val sv < 2 ^ 128 :=
      calc gasOf u.val sv ≤ u.val.length * (2 ^ 64 - 1) := hgle
        _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_le hul (by omega) (by omega)
        _ = 2 ^ 128 := by rw [← Nat.pow_add]
    have h0 : ((0#usize : Usize).val) = 0 := by simp
    step with acc_stats_gas_spec u sv 0#u128 0#usize (by simp) (by
      rw [show ((0#u128 : U128).val) = 0 from rfl, h0, List.drop_zero, Nat.zero_add]; exact hglt)
      as ⟨gg, hgg⟩
    simp only [List.drop_zero, show ((0#u64 : U64).val) = 0 from rfl, show ((0#u128 : U128).val) = 0 from rfl,
      Nat.zero_add] at hn htt hgg
    have hnv : n.val = cntN acc.val sv := hn
    have httv : tt.val = cntT t.val sv := htt
    have hggv : gg.val = gasOf u.val sv := hgg
    -- the next `out`
    have key : ∀ out1 : alloc.vec.Vec (U32 × accumulation.AccStat),
        out1.val.map Bridge.Acc.statEntryOf = out.val.map Bridge.Acc.statEntryOf ++
          (entryFor acc.val t.val u.val sv).toList →
        out1.length ≤ out.length + 1 →
        (do let x1 ← x + 1#usize; stf.acc_stats_loop3 acc t u svcs out1 x1) ⦃ w =>
          w.val.map Bridge.Acc.statEntryOf = out.val.map Bridge.Acc.statEntryOf ++
            (svcs.val.drop x.val).filterMap (entryFor acc.val t.val u.val) ⦄ := by
      intro out1 h1 hl1
      step as ⟨x1, hx1⟩
      have hdec : svcs.length - x1.val < svcs.length - x.val := by scalar_tac
      apply WP.spec_mono (acc_stats_loop3_spec acc t u svcs out1 x1 (by scalar_tac) hcap hfitS
        (by scalar_tac))
      intro w hw
      rw [hw, h1, hx1, hd, ← hsv, List.filterMap_cons]
      cases entryFor acc.val t.val u.val sv <;> simp
    -- the push branch
    have hpush : entryFor acc.val t.val u.val sv ≠ none →
        (do
          let out1 ← (do
            let i1 ← lift (UScalar.cast .U32 n)
            let i2 ← lift (UScalar.cast .U32 tt)
            let i3 ← lift (UScalar.cast .U64 gg)
            alloc.vec.Vec.push out (sv, ({ digests := i1, transfers := i2, gas := i3 } :
              accumulation.AccStat)))
          let x1 ← x + 1#usize
          stf.acc_stats_loop3 acc t u svcs out1 x1) ⦃ w =>
          w.val.map Bridge.Acc.statEntryOf = out.val.map Bridge.Acc.statEntryOf ++
            (svcs.val.drop x.val).filterMap (entryFor acc.val t.val u.val) ⦄ := by
      intro hne
      obtain ⟨b1, b2, b3⟩ := hfitS sv hsvm hne
      try simp only [bind_assoc]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨out1, hout1⟩
      apply key out1 _ (by simp [alloc.vec.Vec.length, hout1])
      have hv1 : i1.val = cntN acc.val sv := by
        rw [hi1, UScalar.cast_val_eq, hnv]; simp only [UScalarTy.numBits]; omega
      have hv2 : i2.val = cntT t.val sv := by
        rw [hi2, UScalar.cast_val_eq, httv]; simp only [UScalarTy.numBits]; omega
      have hv3 : i3.val = gasOf u.val sv := by
        rw [hi3, UScalar.cast_val_eq, hggv]; simp only [UScalarTy.numBits]; omega
      rw [hout1, List.map_append]
      unfold entryFor
      rw [if_neg (fun h => hne (by unfold entryFor; rw [if_pos h]))]
      simp [Bridge.Acc.statEntryOf, Bridge.Acc.accStatOf, hv1, hv2, hv3]
    have hne : ¬ (cntN acc.val sv = 0 ∧ cntT t.val sv = 0 ∧ gasOf u.val sv = 0) →
        entryFor acc.val t.val u.val sv ≠ none := by
      intro h; unfold entryFor; rw [if_neg h]; simp
    split
    · rename_i h1
      have h1' : cntN acc.val sv = 0 := by rw [← hnv]; scalar_tac
      split
      · rename_i h2
        have h2' : cntT t.val sv = 0 := by rw [← httv]; scalar_tac
        split
        · rename_i h3
          have h3' : gasOf u.val sv = 0 := by rw [← hggv]; scalar_tac
          simp only [bind_ok]
          apply key out _ (by omega)
          unfold entryFor; rw [if_pos ⟨h1', h2', h3'⟩]; simp
        · rename_i h3
          exact hpush (hne (fun h => h3 (by have := h.2.2; rw [← hggv] at this; scalar_tac)))
      · rename_i h2
        exact hpush (hne (fun h => h2 (by have := h.2.1; rw [← httv] at this; scalar_tac)))
    · rename_i h1
      exact hpush (hne (fun h => h1 (by have := h.1; rw [← hnv] at this; scalar_tac)))
  · simp only [WP.spec_ok]
    have : svcs.val.length ≤ x.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by svcs.length - x.val
decreasing_by all_goals first | assumption | scalar_decr_tac

/-- The services $\mathbf{S}$ ranges over, as Rust values: the digests' services, the transfers'
    destinations and the gas users. -/
def svcsList (acc : List jam_codec.WorkReport) (t : List jam_work.DeferredTransfer) (u : List (U32 × U64)) :
    List U32 := acc.flatMap digSvcs ++ t.map (·.dest) ++ u.map (·.1)

theorem acc_stats_spec (acc : Slice jam_codec.WorkReport) (t : Slice jam_work.DeferredTransfer)
    (u : Slice (U32 × U64)) (hcap : digCount acc.val + t.length + u.length + 1 < Usize.max)
    (hfitS : StatsFitR acc.val t.val u.val (svcsList acc.val t.val u.val)) :
    stf.acc_stats acc t u ⦃ w => ∃ sv : List U32, AscN sv ∧ (∀ y, y ∈ sv ↔ y ∈ svcsList acc.val t.val u.val) ∧
      w.val.map Bridge.Acc.statEntryOf = sv.filterMap (entryFor acc.val t.val u.val) ⦄ := by
  have hus := Refines.JamReports.usize_max_le
  unfold stf.acc_stats
  step with acc_stats_loop0_spec acc (alloc.vec.Vec.new U32) 0#usize (by simp) (by simp [AscN])
    (by simp; scalar_tac) as ⟨s0, ha0, hm0, hl0⟩
  step with acc_stats_loop1_spec t s0 0#usize (by simp) ha0 (by simp at hl0 ⊢; scalar_tac)
    as ⟨s1, ha1, hm1, hl1⟩
  step with acc_stats_loop2_spec u s1 0#usize (by simp) ha1 (by simp at hl0 hl1 ⊢; scalar_tac)
    as ⟨s2, ha2, hm2, hl2⟩
  have hmem : ∀ y, y ∈ s2.val ↔ y ∈ svcsList acc.val t.val u.val := by
    intro y; rw [hm2, hm1, hm0]; simp [svcsList, or_assoc]
  apply WP.spec_mono (acc_stats_loop3_spec acc t u s2 (alloc.vec.Vec.new _) 0#usize (by simp)
    (by scalar_tac) (fun sv hsv => hfitS sv ((hmem sv).mp hsv)) (by simp at hl0 hl1 hl2 ⊢; scalar_tac))
  intro w hw
  exact ⟨s2.val, ha2, hmem, by simpa using hw⟩

theorem nodup_eraseDups_nat : ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: xs, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups_nat n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp

/-- jam-lean's service list `eraseDups.mergeSort` is strictly ascending. -/
theorem strict_mergeSort_eraseDups (l : List Nat) : (l.eraseDups.mergeSort).Pairwise (· < ·) := by
  have h1 : (l.eraseDups.mergeSort).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) _
  have h2 : (l.eraseDups.mergeSort).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups_nat _ l (le_refl _))
  exact (h1.and h2).imp (fun ⟨ha, hb⟩ => by simp at ha; omega)

/-- Two strictly ascending lists of naturals with the same elements are equal. -/
theorem eq_of_strict (a b : List Nat) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have hna : a.Nodup := ha.imp (fun h e => by subst e; omega)
  have hnb : b.Nodup := hb.imp (fun h e => by subst e; omega)
  have hp : a.Perm b := (List.perm_ext_iff_of_nodup hna hnb).mpr h
  exact hp.eq_of_pairwise (fun x y _ _ h1 h2 => by omega) ha hb

/-- jam-lean's statistics $\mathbf{S}$ over the accounted reports, transfers and gas uses (the `let svcs`
    and `let stats` of `JAM.accumulate`). -/
def jStats (A : List JAM.WorkReport) (t : List JAM.DeferredTransfer) (u : List (Nat × Nat)) :
    List (Nat × JAM.AccStat) :=
  let svcs := ((A.flatMap fun w => w.digests.map (·.service)) ++ t.map (·.dest) ++ u.map (·.1)).eraseDups.mergeSort
  svcs.filterMap fun s =>
    let N : Nat := (A.flatMap fun w => w.digests.filter (·.service == s)).length
    let T : Nat := (t.filter (·.dest == s)).length
    let G : Nat := ((u.filter (·.1 == s)).map (·.2)).sum
    if N = 0 ∧ T = 0 ∧ G = 0 then none else some (s, (N, T, G))

theorem u32_beq (a : U32) (n : Nat) (y : U32) (h : n = y.val) : (a.val == n) = decide (a = y) := by
  subst h
  by_cases e : a = y
  · subst e; simp
  · have : a.val ≠ y.val := fun h' => e (UScalar.eq_of_val_eq h')
    simp [e, this]

theorem cntN_bridge (acc : List jam_codec.WorkReport) (y : U32) :
    ((acc.map workReport).flatMap fun w => w.digests.filter (·.service == y.val)).length = cntN acc y := by
  unfold cntN
  induction acc with
  | nil => rfl
  | cons w acc ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filter_append, List.length_append, ih]
    congr 1
    simp only [workReport, List.filter_map, List.length_map, Function.comp_def, workDigest]
    congr 1; apply List.filter_congr; intro d _
    exact u32_beq _ _ _ rfl

theorem cntT_bridge (t : List jam_work.DeferredTransfer) (y : U32) :
    ((t.map Bridge.Work.transferOf).filter (·.dest == y.val)).length = cntT t y := by
  unfold cntT
  rw [List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro d _
  simp only [Function.comp_def, Bridge.Work.transferOf]
  exact u32_beq _ _ _ rfl

theorem gasOf_bridge (u : List (U32 × U64)) (y : U32) :
    (((u.map Bridge.Acc.gasUseOf).filter (·.1 == y.val)).map (·.2)).sum = gasOf u y := by
  unfold gasOf
  rw [List.filter_map, List.map_map]
  congr 2
  · apply List.filter_congr; intro p _
    simp only [Function.comp_def, Bridge.Acc.gasUseOf]
    exact u32_beq _ _ _ rfl

theorem jamSvcs_eq (acc : List jam_codec.WorkReport) (t : List jam_work.DeferredTransfer) (u : List (U32 × U64)) :
    ((acc.map workReport).flatMap fun w => w.digests.map (·.service)) ++
      (t.map Bridge.Work.transferOf).map (·.dest) ++ (u.map Bridge.Acc.gasUseOf).map (·.1) =
    (svcsList acc t u).map (·.val) := by
  simp only [svcsList, List.map_append, List.map_map, List.flatMap_map, List.map_flatMap, digSvcs,
    workReport, workDigest, Function.comp_def, Bridge.Work.transferOf, Bridge.Acc.gasUseOf]

theorem stats_bridge (acc : List jam_codec.WorkReport) (t : List jam_work.DeferredTransfer)
    (u : List (U32 × U64)) (sv : List U32) (hsv : AscN sv)
    (hm : ∀ y, y ∈ sv ↔ y ∈ svcsList acc t u) :
    sv.filterMap (entryFor acc t u) =
      jStats (acc.map workReport) (t.map Bridge.Work.transferOf) (u.map Bridge.Acc.gasUseOf) := by
  unfold jStats
  rw [jamSvcs_eq]
  have hsvJ : sv.map (·.val) = ((svcsList acc t u).map (·.val)).eraseDups.mergeSort := by
    apply eq_of_strict _ _ hsv (strict_mergeSort_eraseDups _)
    intro x
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups, List.mem_map, List.mem_map]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, (hm y).mp hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, (hm y).mpr hy, e⟩⟩
  simp only []
  rw [← hsvJ, List.filterMap_map]
  apply List.filterMap_congr; intro y _
  simp only [Function.comp_apply, cntN_bridge, cntT_bridge, gasOf_bridge, entryFor]
/-! ## The accounts' last-accumulation slots -/

/-- jam-lean's update of $a_a$ for the accumulated services (the `let accounts` of `JAM.accumulate`). -/
def jLastAcc (slot : Nat) (stats : List (Nat × JAM.AccStat)) (d : JAM.Accounts) : JAM.Accounts :=
  stats.foldl (fun (d : JAM.Accounts) (s, _) =>
    match d.get? s with
    | some a => d.insert s { a with lastAcc := slot }
    | none => d) d

theorem acc_lastacc_spec (slot : U32) (stats : alloc.vec.Vec (U32 × accumulation.AccStat))
    (e : ctx.PartialState) (i : Usize) (hi : i.val ≤ stats.length) (he : Bridge.Acc.StateInv e) :
    stf.accumulate_loop0 slot stats e i ⦃ e' =>
      Bridge.Acc.partialStateOf e' = { Bridge.Acc.partialStateOf e with
        accounts := jLastAcc slot.val ((stats.val.drop i.val).map Bridge.Acc.statEntryOf)
          (Bridge.Acc.partialStateOf e).accounts } ∧ Bridge.Acc.StateInv e' ⦄ := by
  unfold stf.accumulate_loop0
  simp only []
  split
  · have hlt : i.val < stats.val.length := by scalar_tac
    have hd : stats.val.drop i.val = stats.val[i.val] :: stats.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt
    step as ⟨sv, st, hst⟩
    step with sortedMap_get_mut_spec _ u32Nat Bridge.Account.accountOf u32_keyRefines e.accounts sv he.1.1
      as ⟨o, back, hg1, hg2, hg3, hg4⟩
    have hget : (Bridge.Acc.partialStateOf e).accounts.get? sv.val =
        (sortedMap u32Nat Bridge.Account.accountOf e.accounts)[u32Nat sv]? := by
      simp [Bridge.Acc.partialStateOf, Bridge.Account.accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]
    -- the new state, with its bridge
    have key : ∀ sm : jam_collections.SortedMap U32 jam_account.ServiceAccount,
        Bridge.Acc.StateInv { e with accounts := sm } →
        Bridge.Acc.partialStateOf { e with accounts := sm } = { Bridge.Acc.partialStateOf e with accounts :=
          (match (Bridge.Acc.partialStateOf e).accounts.get? sv.val with
          | some a => (Bridge.Acc.partialStateOf e).accounts.insert sv.val { a with lastAcc := slot.val }
          | none => (Bridge.Acc.partialStateOf e).accounts) } →
        (do let i3 ← i + 1#usize; stf.accumulate_loop0 slot stats { e with accounts := sm } i3) ⦃ e' =>
          Bridge.Acc.partialStateOf e' = { Bridge.Acc.partialStateOf e with
            accounts := jLastAcc slot.val ((stats.val.drop i.val).map Bridge.Acc.statEntryOf)
              (Bridge.Acc.partialStateOf e).accounts } ∧ Bridge.Acc.StateInv e' ⦄ := by
      intro sm hinv hbr
      step as ⟨i3, hi3⟩
      have hdec : stats.length - i3.val < stats.length - i.val := by scalar_tac
      apply WP.spec_mono (acc_lastacc_spec slot stats _ i3 (by scalar_tac) hinv)
      rintro e' ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [h1, hbr, hi3, hd, ← hst]
      simp only [List.map_cons, Bridge.Acc.statEntryOf, jLastAcc, List.foldl_cons]
    cases o with
    | none =>
      simp only [bind_ok]
      rw [hg4 rfl]
      apply key e.accounts (by simpa using he) _
      rw [hget, ← hg1]; rfl
    | some a =>
      simp only [bind_ok]
      obtain ⟨hmap, hminv, hmem⟩ := hg3 { a with last_acc := slot } rfl
      obtain ⟨ea, hea, heav⟩ := hg2 a rfl
      apply key _ ?_ ?_
      · refine ⟨⟨hminv, fun e' he' => ?_⟩, he.2⟩
        rcases hmem e' he' with h | h
        · exact he.1.2 e' h
        · rw [h]; have := he.1.2 ea hea; rw [heav] at this; exact this
      · rw [hget, ← hg1]
        simp only [Option.map_some, Bridge.Acc.partialStateOf, Bridge.Account.accountsOf, hmap]
        rfl
  · simp only [WP.spec_ok]
    have : stats.val.length ≤ i.val := by scalar_tac
    refine ⟨?_, he⟩
    simp [List.drop_eq_nil_of_le this, jLastAcc]
termination_by stats.length - i.val
decreasing_by all_goals first | assumption | scalar_decr_tac

/-! ## ξ′ and ω′ -/

theorem acc_hist_spec (pa acc : alloc.vec.Vec jam_codec.HashSet) (j : Usize)
    (hpa : ∀ x ∈ pa.val, Asc x.val) (hfit : acc.length + (pa.length - j.val) ≤ Usize.max) :
    stf.accumulate_loop1 pa acc j ⦃ w => w.val = acc.val ++ pa.val.drop j.val ⦄ := by
  unfold stf.accumulate_loop1
  simp only []
  split
  · have hlt : j.val < pa.val.length := by scalar_tac
    step as ⟨h, hh⟩
    step with clone_set_spec h (hh ▸ hpa _ (List.getElem_mem hlt)) as ⟨h1, hh1⟩
    step as ⟨a1, ha1⟩
    step as ⟨j1, hj1⟩
    have hdec : pa.length - j1.val < pa.length - j.val := by scalar_tac
    apply WP.spec_mono (acc_hist_spec pa a1 j1 hpa (by scalar_tac))
    intro w hw
    rw [hw, ha1, hj1, hh1, hh, List.drop_eq_getElem_cons hlt]
    simp
  · simp only [WP.spec_ok]
    have : pa.val.length ≤ j.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by pa.length - j.val
decreasing_by all_goals first | assumption | scalar_decr_tac

/-- jam-lean's ω′ entry at position `idx` (the `let ready` of `JAM.accumulate`). -/
def jReadyAt (E m slot preSlot : Nat) (rQ : List JAM.ReadyEntry) (preReady : List (List JAM.ReadyEntry))
    (newAcc : JAM.OctetSet) (idx : Nat) : List JAM.ReadyEntry :=
  let i := (m + E - idx) % E
  if i = 0 then JAM.editQueue rQ newAcc
  else if i < slot - preSlot then []
  else JAM.editQueue (preReady.getD idx []) newAcc

theorem editQueue_nil (x : JAM.OctetSet) : JAM.editQueue [] x = [] := rfl

theorem acc_ready_spec (rq : alloc.vec.Vec accumulation.ReadyEntry)
    (pr : alloc.vec.Vec (alloc.vec.Vec accumulation.ReadyEntry)) (na : jam_codec.HashSet)
    (ep m el : U32) (ready : alloc.vec.Vec (alloc.vec.Vec accumulation.ReadyEntry)) (idx : U32)
    (hm : 0 < ep.val → m.val < ep.val) (hidx : idx.val ≤ ep.val)
    (hrq : ∀ e ∈ rq.val, Bridge.Acc.ReadyInv e) (hpr : ∀ q ∈ pr.val, ∀ e ∈ q.val, Bridge.Acc.ReadyInv e)
    (hfit : ready.length + (ep.val - idx.val) ≤ Usize.max) :
    stf.accumulate_loop2 rq pr na ep m el ready idx ⦃ w =>
      w.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf) =
        ready.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf) ++
        (List.range' idx.val (ep.val - idx.val)).map (fun k =>
          let i := (m.val + ep.val - k) % ep.val
          if i = 0 then JAM.editQueue (rq.val.map Bridge.Acc.readyEntryOf) (hashSet na)
          else if i < el.val then []
          else JAM.editQueue ((pr.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf)).getD k []) (hashSet na)) ∧
      ∀ q ∈ w.val, (q ∈ ready.val ∨ ∀ e ∈ q.val, Bridge.Acc.ReadyInv e) ⦄ := by
  unfold stf.accumulate_loop2
  split
  · rename_i hlt
    have hlt' : idx.val < ep.val := by scalar_tac
    have hmE := hm (by omega)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨h, hh⟩
    step as ⟨k, hk⟩
    have hcv : c.val = m.val + ep.val := by
      rw [hc, ha, hb, Refines.JamReports.cast_u64_u32, Refines.JamReports.cast_u64_u32]
    have hfv : f.val = m.val + ep.val - idx.val := by
      rw [hf, hcv, hd, Refines.JamReports.cast_u64_u32]
    have hhv : h.val = (m.val + ep.val - idx.val) % ep.val := by
      rw [hh, hfv, hg, Refines.JamReports.cast_u64_u32]
    have hkv : k.val = (m.val + ep.val - idx.val) % ep.val := by
      rw [hk, UScalar.cast_val_eq, hhv]
      simp only [UScalarTy.numBits]
      have : (m.val + ep.val - idx.val) % ep.val < ep.val := Nat.mod_lt _ (by omega)
      have := ep.hmax; simp [UScalarTy.numBits] at this
      omega
    -- the next entry
    have hrange : List.range' idx.val (ep.val - idx.val) =
        idx.val :: List.range' (idx.val + 1) (ep.val - (idx.val + 1)) := by
      rw [show ep.val - idx.val = (ep.val - (idx.val + 1)) + 1 by omega, List.range'_succ]
    have key : ∀ q : alloc.vec.Vec accumulation.ReadyEntry, ∀ r1 : alloc.vec.Vec (alloc.vec.Vec accumulation.ReadyEntry),
        r1.val = ready.val ++ [q] →
        q.val.map Bridge.Acc.readyEntryOf =
          (if (m.val + ep.val - idx.val) % ep.val = 0 then
            JAM.editQueue (rq.val.map Bridge.Acc.readyEntryOf) (hashSet na)
          else if (m.val + ep.val - idx.val) % ep.val < el.val then []
          else JAM.editQueue ((pr.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf)).getD idx.val [])
            (hashSet na)) →
        (∀ e ∈ q.val, Bridge.Acc.ReadyInv e) →
        (do let idx1 ← idx + 1#u32; stf.accumulate_loop2 rq pr na ep m el r1 idx1) ⦃ w =>
          w.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf) =
            ready.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf) ++
            (List.range' idx.val (ep.val - idx.val)).map (fun k =>
              let i := (m.val + ep.val - k) % ep.val
              if i = 0 then JAM.editQueue (rq.val.map Bridge.Acc.readyEntryOf) (hashSet na)
              else if i < el.val then []
              else JAM.editQueue ((pr.val.map (fun q => q.val.map Bridge.Acc.readyEntryOf)).getD k [])
                (hashSet na)) ∧
          ∀ q ∈ w.val, (q ∈ ready.val ∨ ∀ e ∈ q.val, Bridge.Acc.ReadyInv e) ⦄ := by
      intro q r1 hr1 hq hqi
      step as ⟨idx1, hidx1⟩
      have hdec : ep.val - idx1.val < ep.val - idx.val := by scalar_tac
      apply WP.spec_mono (acc_ready_spec rq pr na ep m el r1 idx1 hm (by scalar_tac) hrq hpr
        (by simp only [alloc.vec.Vec.length, hr1, List.length_append, List.length_singleton] at hfit ⊢
            scalar_tac))
      rintro w ⟨h1, h2⟩
      refine ⟨?_, fun q' hq' => ?_⟩
      · rw [h1, hr1, hidx1, hrange, List.map_append, List.map_cons, List.map_cons, List.map_nil, hq]
        simp
      · rcases h2 q' hq' with h | h
        · rw [hr1] at h
          rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · rw [List.mem_singleton.mp h]; exact Or.inr hqi
        · exact Or.inr h
    split
    · rename_i hk0
      have hk0' : (m.val + ep.val - idx.val) % ep.val = 0 := by rw [← hkv]; scalar_tac
      step with edit_queue_spec (alloc.vec.Vec.deref rq) na (by simpa [alloc.vec.Vec.deref] using hrq)
        as ⟨v, hv1, hv2⟩
      step as ⟨r1, hr1⟩
      apply key v r1 hr1 _ hv2
      rw [if_pos hk0', hv1]; simp [alloc.vec.Vec.deref]
    · rename_i hk0
      have hk0' : (m.val + ep.val - idx.val) % ep.val ≠ 0 := by rw [← hkv]; intro h; exact hk0 (by scalar_tac)
      split
      · rename_i hkl
        step as ⟨r1, hr1⟩
        apply key _ r1 hr1 _ (by simp)
        rw [if_neg hk0', if_pos (by rw [← hkv]; scalar_tac)]; rfl
      · rename_i hkl
        have hkl' : ¬ (m.val + ep.val - idx.val) % ep.val < el.val := by rw [← hkv]; scalar_tac
        step as ⟨i7, hi7⟩
        have hi7v : i7.val = idx.val := by rw [hi7, Refines.JamReports.cast_usize_u32]
        split
        · rename_i hil
          have hil' : idx.val < pr.val.length := by simp [alloc.vec.Vec.len] at hil; scalar_tac
          step as ⟨i9, hi9⟩
          have hi9v : i9.val = idx.val := by rw [hi9, Refines.JamReports.cast_usize_u32]
          step as ⟨v, hv⟩
          have hvm : v ∈ pr.val := by rw [hv]; exact List.getElem_mem (by rw [hi9v]; exact hil')
          step with edit_queue_spec (alloc.vec.Vec.deref v) na
            (by simpa [alloc.vec.Vec.deref] using hpr v hvm) as ⟨v1, hv1, hv2⟩
          step as ⟨r1, hr1⟩
          apply key v1 r1 hr1 _ hv2
          rw [if_neg hk0', if_neg hkl', hv1]
          simp only [alloc.vec.Vec.deref]
          rw [List.getD_eq_getElem _ _ (by simp; exact hil'), List.getElem_map, hv]
          simp [hi9v]
        · rename_i hil
          have hil' : ¬ idx.val < pr.val.length := by simp [alloc.vec.Vec.len] at hil; scalar_tac
          step as ⟨r1, hr1⟩
          apply key _ r1 hr1 _ (by simp)
          rw [if_neg hk0', if_neg hkl', List.getD_eq_default _ _ (by simp; omega)]
          rfl
  · simp only [WP.spec_ok]
    have : ep.val - idx.val = 0 := by scalar_tac
    simp only [this, List.range'_zero, List.map_nil, List.append_nil, true_and]
    exact fun q hq => Or.inl hq
termination_by ep.val - idx.val
decreasing_by all_goals first | assumption | scalar_decr_tac

theorem statsOf_eq : Spec.AccTop.statsOf = jStats := rfl

theorem rQOf_eq : Spec.AccTop.rQOf = jRQ := rfl

/-- `StatsFitR` from the bound on jam-lean's statistics. -/
theorem statsFitR_of (acc : List jam_codec.WorkReport) (t : List jam_work.DeferredTransfer)
    (u : List (U32 × U64))
    (h : ∀ x ∈ jStats (acc.map workReport) (t.map Bridge.Work.transferOf) (u.map Bridge.Acc.gasUseOf),
      x.2.1 < 2 ^ 32 ∧ x.2.2.1 < 2 ^ 32 ∧ x.2.2.2 < 2 ^ 64) :
    StatsFitR acc t u (svcsList acc t u) := by
  intro sv hsv hne
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : x ∈ jStats (acc.map workReport) (t.map Bridge.Work.transferOf) (u.map Bridge.Acc.gasUseOf) := by
    unfold jStats
    simp only []
    rw [jamSvcs_eq, List.mem_filterMap]
    refine ⟨sv.val, ?_, ?_⟩
    · rw [(List.mergeSort_perm _ _).mem_iff, List.mem_eraseDups]; exact List.mem_map_of_mem hsv
    · have := hx; unfold entryFor at this
      simp only [cntN_bridge, cntT_bridge, gasOf_bridge]; exact this
  have hb := h x hmem
  unfold entryFor at hx
  split at hx
  · cases hx
  · cases hx; exact hb

/-! ## The theorem -/

section
variable (P : JAM.Params) (A : JAM.AccState) (slot : Nat) (R : List JAM.WorkReport)

/-- **`AccSeqOK`**: acc_seq's `SeqOK` at the setup's $(\mathbf{R}^*, g, \text{rounds})$, from no transfers,
    the prior partial state and its always-accumulate services (discharges by kind: see `SeqOK`). -/
def AccSeqOK : Prop :=
  Refines.JamAccumulate.Seq.SeqOK P A.entropy slot (Spec.Acc.accPrep P A slot R).2.2
    (Spec.Acc.accPrep P A slot R).2.1 [] (Spec.Acc.accPrep P A slot R).1 A.pstate A.pstate.alwaysAcc

/-- **`AccRunCap`** (physical capacity, on jam-lean's run): the accounted reports' digests and the run's
    transfers and gas uses fit vectors. -/
def AccRunCap : Prop :=
  ∀ res, JAM.accSeq P A.entropy slot (Spec.Acc.accPrep P A slot R).2.2 (Spec.Acc.accPrep P A slot R).2.1 []
      (Spec.Acc.accPrep P A slot R).1 A.pstate A.pstate.alwaysAcc = .ok res →
    (((Spec.Acc.accPrep P A slot R).1.take res.1).map (·.digests.length)).sum + res.2.2.2.2.length +
      res.2.2.2.1.length + 1 < Usize.max ∧ res.2.2.1.length < Usize.max

/-- **`AccStatsFit`** (on jam-lean's run): every statistics entry $(s, (N, T, G))$ has $N, T < 2^{32}$ and
    $G < 2^{64}$, the widths of the Rust `AccStat`. -/
def AccStatsFit : Prop :=
  ∀ res, JAM.accSeq P A.entropy slot (Spec.Acc.accPrep P A slot R).2.2 (Spec.Acc.accPrep P A slot R).2.1 []
      (Spec.Acc.accPrep P A slot R).1 A.pstate A.pstate.alwaysAcc = .ok res →
    ∀ x ∈ Spec.AccTop.statsOf ((Spec.Acc.accPrep P A slot R).1.take res.1) res.2.2.2.2 res.2.2.2.1,
      x.2.1 < 2 ^ 32 ∧ x.2.2.1 < 2 ^ 32 ∧ x.2.2.2 < 2 ^ 64

/-- **`AccDigestsFit`**: the block's reports and the reports queued in ω carry fewer than $2^{32}$ digests
    in all. It bounds every statistics entry's $N$ (`accStatsFit_of`). -/
def AccDigestsFit : Prop :=
  Spec.AccTop.wsum (·.digests.length) R + Spec.AccTop.wsum (·.digests.length) (A.ready.flatten.map (·.1)) < 2 ^ 32

/-- **`AccStatsFitTG`**: the $T$ and $G$ parts of `AccStatsFit`. -/
def AccStatsFitTG : Prop :=
  ∀ res, JAM.accSeq P A.entropy slot (Spec.Acc.accPrep P A slot R).2.2 (Spec.Acc.accPrep P A slot R).2.1 []
      (Spec.Acc.accPrep P A slot R).1 A.pstate A.pstate.alwaysAcc = .ok res →
    ∀ x ∈ Spec.AccTop.statsOf ((Spec.Acc.accPrep P A slot R).1.take res.1) res.2.2.2.2 res.2.2.2.1,
      x.2.2.1 < 2 ^ 32 ∧ x.2.2.2 < 2 ^ 64

/-- **`AccDigestsFit` from the queue and report bounds** and the params condition $I \cdot C \cdot (E+1) < 2^{32}$. -/
theorem accDigestsFit_of (hA : Spec.AccTop.ReadyBound P A) (hR : Spec.AccTop.ReportsBound P R)
    (hp : P.maxPackageItems * P.coreCount * (P.epochLen + 1) < 2 ^ 32) : AccDigestsFit A R :=
  Nat.lt_of_le_of_lt (Spec.AccTop.digests_le_of_bounds P A R hA hR) hp

/-- **`AccGasBound`** (a per-block state assumption, Adam 2026-11-30; loosened from $2^{32}$ on
    2026-12-01): the block's accumulation gas $g = \max(\mathsf{G}_T, \mathsf{G}_A \cdot \mathsf{C} +
    \sum \chi_Z)$ is below $2^{36}$. What the proofs need: the statistics' gas sum
    $G \le g + g \lfloor g/575 \rfloor < 2^{64}$ (`accStatsFitTG_of`, so about $g < 2^{36.58}$) and
    $\lfloor g/575 \rfloor < 2^{32}$ (`StfCap.accSeqOK_of`); $2^{36}$ is the round bound below both. -/
def AccGasBound : Prop := (Spec.Acc.accPrep P A slot R).2.1 < 2 ^ 36

/-- **`AccStatsFitTG` from the handler facts and `AccGasBound`**: $575 T \le g < 2^{36}$ (so $T < 2^{27}$)
    and $G \le g + g \lfloor g/575 \rfloor < 2^{36} + 2^{36} \cdot 2^{27} < 2^{64}$
    (`Spec.AccGas.stats_TG_le`). -/
theorem accStatsFitTG_of (hP : Spec.AccGas.PsiAGasOK P A.entropy slot) (hg : AccGasBound P A slot R) :
    AccStatsFitTG P A slot R := by
  intro res hres x hx
  obtain ⟨hT, hG⟩ := Spec.AccGas.stats_TG_le P A slot R hP res hres x hx
  unfold AccGasBound at hg
  generalize (Spec.Acc.accPrep P A slot R).2.1 = g at hg hT hG
  have h1 : g / 575 < 2 ^ 27 := by omega
  have h2 : g * (g / 575) ≤ g * 2 ^ 27 := Nat.mul_le_mul_left _ (Nat.le_of_lt h1)
  constructor <;> omega

/-- **`AccStatsFit` from its $N$ part (`AccDigestsFit`) and its $T$, $G$ parts.** -/
theorem accStatsFit_of (hN : AccDigestsFit A R) (hTG : AccStatsFitTG P A slot R) : AccStatsFit P A slot R := by
  intro res hres x hx
  exact ⟨Nat.lt_of_le_of_lt (Spec.AccTop.stats_N_le P A slot R res.1 _ _ x hx) hN, hTG res hres x hx⟩

end

/-- **The accumulation STF equals jam-lean's `JAM.accumulate`.** -/
theorem accumulate_spec {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (inv : I) (params : jam_work.Params) (pre : accumulation.AccState)
    (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : Bridge.Acc.AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hseq : AccSeqOK (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hcap : PrepCap pre reports ∧ AccRunCap (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hst : AccStatsFit (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport)) :
    stf.accumulate invI memI inst inv params pre slot reports ⦃ x =>
      match x.1 with
      | .Ok res => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .ok (Bridge.Acc.accResultOf res) ∧
          Bridge.Acc.AccStateInv res.state ∧ AscO res.outputs.val
      | .Err err => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .error (Bridge.Acc.accErrorOf err) ⦄ := by
  obtain ⟨hpc, hrc⟩ := hcap
  unfold stf.accumulate
  step with acc_prep_spec params pre slot reports hpre hrep hpc as ⟨rs, rq, g, rounds, hprep, hg0, hrqJ, hrsI, hrqI, hrsl⟩
  have hclone := cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_u64
    pre.pstate.always_acc
  simp only [jam_collections.SortedMap.Insts.CoreCloneClone] at hclone
  rw [hclone]
  simp only [bind_ok]
  step as ⟨s0, hs0⟩
  have hs0v : s0.val = [] := by rw [hs0]; rfl
  have hent : (Bridge.Acc.accStateOf pre).entropy = octets32 pre.entropy := rfl
  have hps : (Bridge.Acc.accStateOf pre).pstate = Bridge.Acc.partialStateOf pre.pstate := rfl
  have haa : (Bridge.Acc.partialStateOf pre.pstate).alwaysAcc = sortedMap u32Nat (·.val) pre.pstate.always_acc := rfl
  have hdrs : (alloc.vec.Vec.deref rs).val = rs.val := by simp [alloc.vec.Vec.deref]
  have hgI : ((g.val.toNat : Nat) : Int) = g.val := Int.toNat_of_nonneg hg0
  have hfitS : Spec.Acc.SeqFits (Bridge.Work.paramsOf params) (octets32 pre.entropy) slot.val rounds.val g.val
      ((s0.val).map Bridge.Work.transferOf) ((alloc.vec.Vec.deref rs).val.map workReport)
      (Bridge.Acc.partialStateOf pre.pstate) (sortedMap u32Nat (·.val) pre.pstate.always_acc) := by
    unfold Spec.Acc.AccFits at hfit
    rw [hprep] at hfit
    rw [hs0v, hdrs, ← hgI, ← haa, ← hps, ← hent]
    exact hfit
  have hseqS : Refines.JamAccumulate.Seq.SeqOK (Bridge.Work.paramsOf params) (octets32 pre.entropy) slot.val
      rounds.val g.val ((s0.val).map Bridge.Work.transferOf) ((alloc.vec.Vec.deref rs).val.map workReport)
      (Bridge.Acc.partialStateOf pre.pstate) (sortedMap u32Nat (·.val) pre.pstate.always_acc) := by
    unfold AccSeqOK at hseq
    rw [hprep] at hseq
    rw [hs0v, hdrs, ← hgI, ← haa, ← hps, ← hent]
    exact hseq
  step with Refines.JamAccumulate.SeqR.acc_seq_spec invI memI inst Rm hinv hok hH h64 params pre.entropy slot
    rounds inv g s0 (alloc.vec.Vec.deref rs) pre.pstate pre.pstate.always_acc hpre.2.2 hpre.2.2.2 hfitS hseqS
    as ⟨r, inv1, hr⟩
  -- jam-lean's accumulate through its parts, at the setup's values
  have hacc : JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport) =
      (JAM.accSeq (Bridge.Work.paramsOf params) (octets32 pre.entropy) slot.val rounds.val g.val
          ((s0.val).map Bridge.Work.transferOf) ((alloc.vec.Vec.deref rs).val.map workReport)
          (Bridge.Acc.partialStateOf pre.pstate) (sortedMap u32Nat (·.val) pre.pstate.always_acc)).bind fun x =>
        .ok (Spec.AccTop.accFinish (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
          (reports.val.map workReport) (rs.val.map workReport) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
    rw [Spec.AccTop.accumulate_eq, hprep, hs0v, hdrs, ← hgI, ← haa, ← hps, ← hent]
    rfl
  cases r with
  | Err err =>
    simp only [WP.spec_ok]
    simp only at hr
    rw [hacc, hr]; rfl
  | Ok x =>
    obtain ⟨n, e1, b, u, t⟩ := x
    simp only at hr
    obtain ⟨hseqEq, he1, hnl⟩ := hr
    simp only []
    have hseqJ : JAM.accSeq (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre).entropy slot.val
        (Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
          (reports.val.map workReport)).2.2
        (Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
          (reports.val.map workReport)).2.1 []
        (Spec.Acc.accPrep (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
          (reports.val.map workReport)).1
        (Bridge.Acc.accStateOf pre).pstate (Bridge.Acc.accStateOf pre).pstate.alwaysAcc =
        .ok (n.val, Bridge.Acc.partialStateOf e1, b.val.map Bridge.Acc.outputOf,
          u.val.map Bridge.Acc.gasUseOf, t.val.map Bridge.Work.transferOf) := by
      rw [hprep]; simp only []
      rw [hgI, hent, hps, haa, ← hseqEq, hs0v, hdrs]; rfl
    have hrcJ := hrc _ hseqJ
    have hstJ := hst _ hseqJ
    simp only [hprep] at hrcJ hstJ
    have hnl' : n.val ≤ rs.val.length := by simpa [Slice.length, hdrs] using hnl
    step as ⟨acc, hacc_v⟩
    have hacc' : acc.val = rs.val.take n.val := by rw [hacc_v]; simp [List.slice]
    have hdt : (alloc.vec.Vec.deref t).val = t.val := by simp [alloc.vec.Vec.deref]
    have hdu : (alloc.vec.Vec.deref u).val = u.val := by simp [alloc.vec.Vec.deref]
    have hdig : digCount acc.val = (((rs.val.map workReport).take n.val).map (·.digests.length)).sum := by
      rw [hacc', ← List.map_take, List.map_map]; unfold digCount; congr 1
      apply List.map_congr_left; intro w _; simp [workReport]
    have haccJ : (rs.val.map workReport).take n.val = acc.val.map workReport := by
      rw [hacc', List.map_take]
    rw [haccJ] at hstJ
    rw [statsOf_eq] at hstJ
    have hfitR := statsFitR_of acc.val t.val u.val hstJ
    step with acc_stats_spec acc (alloc.vec.Vec.deref t) (alloc.vec.Vec.deref u)
      (by simp only [Slice.length, hdt, hdu, hdig]; simp only [List.length_map] at hrcJ; omega)
      (by rw [hdt, hdu]; exact hfitR) as ⟨stats, sv, hsvA, hsvM, hstats⟩
    rw [hdt, hdu] at hsvM hstats
    have hstatsJ : stats.val.map Bridge.Acc.statEntryOf =
        Spec.AccTop.statsOf (acc.val.map workReport) (t.val.map Bridge.Work.transferOf)
          (u.val.map Bridge.Acc.gasUseOf) := by
      rw [hstats, stats_bridge acc.val t.val u.val sv hsvA hsvM, statsOf_eq]
    step with acc_lastacc_spec slot stats e1 0#usize (by simp) he1 as ⟨e2, he2, he2i⟩
    simp only [show ((0#usize : Usize).val) = 0 by simp, List.drop_zero] at he2
    have haccI : ∀ w ∈ acc.val, ReportSorted w := by
      intro w hw; rw [hacc'] at hw; exact hrsI w (List.mem_of_mem_take hw)
    have haccl : acc.val.length ≤ rs.val.length := by rw [hacc']; exact List.length_take_le' _ _
    have hpc3 := hpc.2.2
    step with pkgs_spec acc (by
      simp only [Slice.length] at hpc3 hrsl ⊢; omega) as ⟨na, hna1, hna2⟩
    have hnaJ : hashSet na = JAM.pkgs (acc.val.map workReport) := hashSet_pkgs acc.val na hna2
    have hpaI : ∀ x ∈ pre.accumulated.val, Asc x.val := hpre.2.1
    step with acc_hist_spec pre.accumulated (alloc.vec.Vec.new _) 1#usize hpaI
      (by simp; unfold PrepCap totalLen at hpc; scalar_tac) as ⟨hist, hhist⟩
    rw [show (alloc.vec.Vec.new jam_codec.HashSet).val = [] from rfl, List.nil_append] at hhist
    apply WP.spec_bind (Pₘ := fun m : U32 => m.val = slot.val % params.epoch_len.val)
    · split
      · rename_i h0
        simp only [WP.spec_ok]
        have : params.epoch_len.val = 0 := by rw [h0]; rfl
        rw [this, Nat.mod_zero]
      · step as ⟨m, hm⟩; exact hm
    intro m hm
    apply WP.spec_bind (Pₘ := fun el : U32 => el.val = slot.val - pre.slot.val)
    · split
      · step as ⟨el, hel⟩; exact hel
      · rename_i h; simp only [WP.spec_ok]; have : slot.val < pre.slot.val := by scalar_tac
        show (0 : Nat) = _; omega
    intro el hel
    have hE32 := params.epoch_len.hmax
    simp only [UScalarTy.numBits] at hE32
    step with acc_ready_spec rq pre.ready na params.epoch_len m el (alloc.vec.Vec.new _) 0#u32
      (fun h => by rw [hm]; exact Nat.mod_lt _ h) (by simp) hrqI hpre.1
      (by simp; simp at hE32; omega) as ⟨rd, hrd, hrdI⟩
    have hhl : hist.val.length < Usize.max := by
      rw [hhist, List.length_drop]
      have := pre.accumulated.property
      have h32 : 2 ^ 32 ≤ Usize.max := by omega
      omega
    step as ⟨hist1, hhist1⟩
    have hbl : b.val.length < Usize.max := by simpa using hrcJ.2
    step with sort_outputs_spec (alloc.vec.Vec.deref b) (by simpa [Slice.length, alloc.vec.Vec.deref] using hbl)
      as ⟨outs, houtsA, houts⟩
    have hdb : (alloc.vec.Vec.deref b).val = b.val := by simp [alloc.vec.Vec.deref]
    rw [hdb] at houts
    rw [show (alloc.vec.Vec.new (alloc.vec.Vec accumulation.ReadyEntry)).val = [] from rfl, List.map_nil,
      List.nil_append] at hrd
    simp only [show ((0#u32 : U32).val) = 0 from rfl, Nat.sub_zero, ← List.range_eq_range'] at hrd
    refine ⟨?_, ⟨?_, ?_, he2i⟩, houtsA⟩
    · rw [hnaJ, hm, hel, hrqJ] at hrd
      rw [hacc, hseqEq]
      show Except.ok _ = Except.ok _
      congr 1
      unfold Spec.AccTop.accFinish
      simp only [Bridge.Acc.accResultOf, Bridge.Acc.accStateOf, haccJ, hstatsJ, houts, hhist1, hhist,
        List.map_append, List.map_drop, List.map_cons, List.map_nil, hnaJ, hrd, he2]
      rfl
    · intro q hq e he
      rcases hrdI q hq with h | h
      · simp [show (alloc.vec.Vec.new (alloc.vec.Vec accumulation.ReadyEntry)).val = [] from rfl] at h
      · exact h e he
    · intro a ha
      rw [hhist1, hhist] at ha
      rcases List.mem_append.mp ha with h | h
      · exact hpaI a (List.mem_of_mem_drop h)
      · rw [List.mem_singleton.mp h]; exact hna1

/-- **`accumulate_spec` with `AccStatsFit` split**: its $N$ part is the digest bound `AccDigestsFit` on the
    block's reports and the prior ready queue; its $T$ and $G$ parts remain as `AccStatsFitTG`. -/
theorem accumulate_spec_digests {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (inv : I) (params : jam_work.Params) (pre : accumulation.AccState)
    (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : Bridge.Acc.AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hseq : AccSeqOK (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hcap : PrepCap pre reports ∧ AccRunCap (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hN : AccDigestsFit (Bridge.Acc.accStateOf pre) (reports.val.map workReport))
    (hTG : AccStatsFitTG (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport)) :
    stf.accumulate invI memI inst inv params pre slot reports ⦃ x =>
      match x.1 with
      | .Ok res => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .ok (Bridge.Acc.accResultOf res) ∧
          Bridge.Acc.AccStateInv res.state ∧ AscO res.outputs.val
      | .Err err => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .error (Bridge.Acc.accErrorOf err) ⦄ :=
  accumulate_spec invI memI inst Rm hinv hok hH h64 inv params pre slot reports hpre hrep hfit hseq hcap
    (accStatsFit_of _ _ _ _ hN hTG)

/-- **`accumulate_spec` with `AccStatsFit` discharged** from the digest bound `AccDigestsFit`, the
    handler facts (`Spec.AccGas.psiAGasOK_holds`, proved) and the per-block state assumption
    `AccGasBound`. -/
theorem accumulate_spec_gas {I M T : Type} (invI : invoke.Invoke I M) (memI : jam_pvm.mem.Mem M)
    (inst : jam_hash.Blake2b256 T) (Rm : M → PVM.Memory → Prop)
    (hinv : Refines.JamAccumulate.InvokeRefinesInv invI Rm) (hok : Bridge.Pvm.MemOK memI Rm)
    (hH : HashRefines inst.hash256)
    (h64 : 2 ^ 32 < Usize.max) (inv : I) (params : jam_work.Params) (pre : accumulation.AccState)
    (slot : U32) (reports : Slice jam_codec.WorkReport)
    (hpre : Bridge.Acc.AccStateInv pre) (hrep : ∀ r ∈ reports.val, ReportSorted r)
    (hfit : Spec.Acc.AccFits (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hseq : AccSeqOK (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hcap : PrepCap pre reports ∧ AccRunCap (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport))
    (hN : AccDigestsFit (Bridge.Acc.accStateOf pre) (reports.val.map workReport))
    (hg : AccGasBound (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
      (reports.val.map workReport)) :
    stf.accumulate invI memI inst inv params pre slot reports ⦃ x =>
      match x.1 with
      | .Ok res => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .ok (Bridge.Acc.accResultOf res) ∧
          Bridge.Acc.AccStateInv res.state ∧ AscO res.outputs.val
      | .Err err => JAM.accumulate (Bridge.Work.paramsOf params) (Bridge.Acc.accStateOf pre) slot.val
            (reports.val.map workReport) = .error (Bridge.Acc.accErrorOf err) ⦄ :=
  accumulate_spec_digests invI memI inst Rm hinv hok hH h64 inv params pre slot reports hpre hrep hfit hseq hcap
    hN (accStatsFitTG_of _ _ _ _ (Spec.AccGas.psiAGasOK_holds _ _ _) hg)

end Refines.JamAccumulate.Stf
