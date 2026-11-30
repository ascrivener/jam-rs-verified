import Generated.JamCollections.Funs
import Bridge.JamCollections
import Spec.JamCollections

/-! # The Rust collections refine Std's ordered maps and sets

Each theorem states that an operation of `crates/jam-collections`, as translated by Aeneas,
terminates without panicking and does to the bridged map or set (`Bridge.JamCollections`) exactly
what the corresponding `Std.ExtTreeMap`/`Std.ExtTreeSet` operation does, keeping the invariant
(keys strictly ascending).

**Hypothesis** `KeyRefines inst bk`: the Rust key comparison is `compare` on the bridged keys. It is
proved for each `Key` instance (`u32_keyRefines`, `octets32_keyRefines`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCollections

open jam_collections Bridge.JamCollections Spec.Collections

set_option linter.unusedSectionVars false

/-- The hypothesis on a `Key` instance: Rust's `key_cmp` is jam-lean's `compare` on the bridged
    keys. -/
def KeyRefines {K K' : Type} [Ord K'] (inst : Key K) (bk : K → K') : Prop :=
  ∀ a b, inst.key_cmp a b ⦃ o => o = compare (bk a) (bk b) ⦄

/-- The hypothesis on a `Clone` instance (only `SortedMap::remove` uses one, for a placeholder whose
    value is never used): cloning never fails. -/
def CloneTotal {V : Type} (inst : core.clone.Clone V) : Prop := ∀ x, inst.clone x ⦃ _ => True ⦄

variable {K V K' V' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
  [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]

theorem key_lt_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk) (a b : K) :
    key_lt inst a b ⦃ r => (r = true ↔ compare (bk a) (bk b) = .lt) ⦄ := by
  unfold key_lt
  step with hkey a b as ⟨o, ho⟩
  subst ho
  rcases compare (bk a) (bk b) <;> simp

/-! ## Construction -/

/-- `SortedMap::empty` is the empty map, and satisfies the invariant. -/
theorem sortedMap_empty_spec (inst : Key K) (bk : K → K') (bv : V → V') :
    SortedMap.empty V inst ⦃ m => sortedMap bk bv m = ∅ ∧ MapInv bk m ⦄ := by
  simp [SortedMap.empty, sortedMap, MapInv, Asc]

/-- Loop of `entries_strictly_ascending`: from index `i ≥ 1`, it says whether every adjacent pair of
    keys from `(i - 1, i)` on is in order. -/
theorem entries_strictly_ascending_loop_spec (inst : Key K) (bk : K → K')
    (hkey : KeyRefines inst bk) (v : Slice (Entry K V)) (i : Usize) (hi : 1 ≤ i.val) :
    entries_strictly_ascending_loop inst v i ⦃ r => (r = true ↔ ∀ j (hj : j + 1 < v.val.length),
      i.val ≤ j + 1 → compare (bk v.val[j].key) (bk v.val[j + 1].key) = .lt) ⦄ := by
  unfold entries_strictly_ascending_loop
  have hlt := key_lt_spec inst bk hkey
  step*
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

/-- `SortedMap::from_sorted v` returns `Some v` exactly when `v` satisfies the invariant (keys
    strictly ascending), and `None` otherwise. -/
theorem sortedMap_from_sorted_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (v : alloc.vec.Vec (Entry K V)) :
    SortedMap.from_sorted inst v ⦃ r =>
      (∀ m, r = some m → m = v ∧ MapInv bk m) ∧ (r = none → ¬ MapInv bk v) ⦄ := by
  unfold SortedMap.from_sorted
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hl := entries_strictly_ascending_loop_spec inst bk hkey (alloc.vec.Vec.deref v) 1#usize
    (by simp)
  step with hl as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok, Option.some.injEq, forall_eq', true_and, reduceCtorEq, false_implies,
      and_true, MapInv]
    rw [← hd]
    exact asc_of_adjacent (fun e => bk e.key) _ (fun j hj => (hb.mp ‹_›) j hj (by simp))
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, MapInv]
    intro _ hsort
    rw [← hd] at hsort
    exact ‹¬ b = true› (hb.mpr (fun j hj _ => adjacent_of_asc (fun e => bk e.key) _ hsort j hj))

/-- `SortedSet::empty` is the empty set, and satisfies the invariant. -/
theorem sortedSet_empty_spec (inst : Key K) (bk : K → K') :
    SortedSet.empty inst ⦃ s => sortedSet bk s = ∅ ∧ SetInv bk s ⦄ := by
  simp [SortedSet.empty, sortedSet, SetInv, Asc]

/-- Loop of `strictly_ascending`, as `entries_strictly_ascending_loop_spec`. -/
theorem strictly_ascending_loop_spec (inst : Key K) (bk : K → K')
    (hkey : KeyRefines inst bk) (v : Slice K) (i : Usize) (hi : 1 ≤ i.val) :
    strictly_ascending_loop inst v i ⦃ r => (r = true ↔ ∀ j (hj : j + 1 < v.val.length),
      i.val ≤ j + 1 → compare (bk v.val[j]) (bk v.val[j + 1]) = .lt) ⦄ := by
  unfold strictly_ascending_loop
  have hlt := key_lt_spec inst bk hkey
  step*
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

/-- `SortedSet::from_sorted v` returns `Some v` exactly when `v` satisfies the invariant (strictly
    ascending), and `None` otherwise. -/
theorem sortedSet_from_sorted_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (v : alloc.vec.Vec K) :
    SortedSet.from_sorted inst v ⦃ r =>
      (∀ s, r = some s → s = v ∧ SetInv bk s) ∧ (r = none → ¬ SetInv bk v) ⦄ := by
  unfold SortedSet.from_sorted
  have hd : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hl := strictly_ascending_loop_spec inst bk hkey (alloc.vec.Vec.deref v) 1#usize (by simp)
  step with hl as ⟨b, hb⟩
  split
  · simp only [WP.spec_ok, Option.some.injEq, forall_eq', true_and, reduceCtorEq, false_implies,
      and_true, SetInv]
    rw [← hd]
    exact asc_of_adjacent bk _ (fun j hj => (hb.mp ‹_›) j hj (by simp))
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, SetInv]
    intro _ hsort
    rw [← hd] at hsort
    exact ‹¬ b = true› (hb.mpr (fun j hj _ => adjacent_of_asc bk _ hsort j hj))

/-! ## Lookup -/

/-- In a strictly ascending list, earlier elements are below later ones. -/
theorem asc_getElem_lt {γ : Type} (f : γ → K') (l : List γ) (h : Asc (l.map f)) {i j : Nat}
    (hij : i < j) (hj : j < l.length) :
    compare (f (l[i]'(by omega))) (f l[j]) = .lt := by
  unfold Asc at h
  rw [List.pairwise_iff_getElem] at h
  have := h i j (by simp; omega) (by simp; omega) hij
  simpa only [List.getElem_map] using this

/-- What the binary search finds, for a list `l` read through `f` and a sought key `k'`: `(true, i)`
    with element `i` equal to `k'`, or `(false, i)` with every element before `i` below `k'` and every
    element from `i` on above it. -/
def Found {γ : Type} (f : γ → K') (k' : K') (l : List γ) (r : Bool × Usize) : Prop :=
  if r.1 then ∃ h : r.2.val < l.length, f l[r.2.val] = k'
  else r.2.val ≤ l.length ∧
    (∀ j (hj : j < l.length), j < r.2.val → compare (f l[j]) k' = .lt) ∧
    (∀ j (hj : j < l.length), r.2.val ≤ j → compare (f l[j]) k' = .gt)

theorem sortedMap_find_loop_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (v : alloc.vec.Vec (Entry K V)) (k : K) (h : MapInv bk v) (lo hi : Usize)
    (hlh : lo.val ≤ hi.val) (hhi : hi.val ≤ v.val.length)
    (hlo_lt : ∀ j (hj : j < v.val.length), j < lo.val → compare (bk v.val[j].key) (bk k) = .lt)
    (hhi_gt : ∀ j (hj : j < v.val.length), hi.val ≤ j → compare (bk v.val[j].key) (bk k) = .gt) :
    SortedMap.find_loop inst v k lo hi ⦃ r => Found (fun x : Entry K V => bk x.key) (bk k) v.val r ⦄ := by
  unfold SortedMap.find_loop
  split
  · step*
    have hmid : mid.val < v.val.length := by scalar_tac
    have hmid' : lo.val ≤ mid.val ∧ mid.val < hi.val := by scalar_tac
    step with hkey e.key k as ⟨o, ho⟩
    split
    · -- key below `k`: everything up to `mid` is below
      have hlt : compare (bk v.val[mid.val].key) (bk k) = .lt := by rw [← e_post]; exact ho.symm
      step*
      · intro j hj hjlo
        rcases Nat.lt_or_ge j mid.val with hjm | hjm
        · exact lt_trans (asc_getElem_lt (fun x : Entry K V => bk x.key) v.val h hjm hmid) hlt
        · have : j = mid.val := by scalar_tac
          subst this; exact hlt
    · simp only [WP.spec_ok, Found, ↓reduceIte]
      exact ⟨hmid, by rw [← e_post]; exact Std.LawfulEqCmp.eq_of_compare ho.symm⟩
    · -- key above `k`: everything from `mid` on is above
      have hgt : compare (bk v.val[mid.val].key) (bk k) = .gt := by rw [← e_post]; exact ho.symm
      step*
      · intro j hj hjm
        rcases Nat.lt_or_ge mid.val j with hjm' | hjm'
        · have h1 := asc_getElem_lt (fun x : Entry K V => bk x.key) v.val h hjm' hj
          rw [Std.OrientedCmp.gt_iff_lt] at hgt ⊢
          exact lt_trans hgt h1
        · have : j = mid.val := by scalar_tac
          subst this; exact hgt
  · simp only [WP.spec_ok, Found, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by scalar_tac, hlo_lt, fun j hj hj' => hhi_gt j hj (by scalar_tac)⟩
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

theorem sortedMap_find_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (m : SortedMap K V) (k : K) (h : MapInv bk m) :
    SortedMap.find inst m k ⦃ r => Found (fun x : Entry K V => bk x.key) (bk k) m.val r ⦄ := by
  unfold SortedMap.find
  exact sortedMap_find_loop_spec inst bk hkey m k h 0#usize _ (by simp) (by simp)
    (fun j _ hj => by simp at hj) (fun j hj hj' => by simp at hj'; omega)

theorem sortedSet_find_loop_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (v : alloc.vec.Vec K) (k : K) (h : SetInv bk v) (lo hi : Usize)
    (hlh : lo.val ≤ hi.val) (hhi : hi.val ≤ v.val.length)
    (hlo_lt : ∀ j (hj : j < v.val.length), j < lo.val → compare (bk v.val[j]) (bk k) = .lt)
    (hhi_gt : ∀ j (hj : j < v.val.length), hi.val ≤ j → compare (bk v.val[j]) (bk k) = .gt) :
    SortedSet.find_loop inst v k lo hi ⦃ r => Found bk (bk k) v.val r ⦄ := by
  unfold SortedSet.find_loop
  split
  · step*
    have hmid : mid.val < v.val.length := by scalar_tac
    have hmid' : lo.val ≤ mid.val ∧ mid.val < hi.val := by scalar_tac
    step with hkey t k as ⟨o, ho⟩
    split
    · -- key below `k`: everything up to `mid` is below
      have hlt : compare (bk v.val[mid.val]) (bk k) = .lt := by rw [← t_post]; exact ho.symm
      step*
      · intro j hj hjlo
        rcases Nat.lt_or_ge j mid.val with hjm | hjm
        · exact lt_trans (asc_getElem_lt bk v.val h hjm hmid) hlt
        · have : j = mid.val := by scalar_tac
          subst this; exact hlt
    · simp only [WP.spec_ok, Found, ↓reduceIte]
      exact ⟨hmid, by rw [← t_post]; exact Std.LawfulEqCmp.eq_of_compare ho.symm⟩
    · -- key above `k`: everything from `mid` on is above
      have hgt : compare (bk v.val[mid.val]) (bk k) = .gt := by rw [← t_post]; exact ho.symm
      step*
      · intro j hj hjm
        rcases Nat.lt_or_ge mid.val j with hjm' | hjm'
        · have h1 := asc_getElem_lt bk v.val h hjm' hj
          rw [Std.OrientedCmp.gt_iff_lt] at hgt ⊢
          exact lt_trans hgt h1
        · have : j = mid.val := by scalar_tac
          subst this; exact hgt
  · simp only [WP.spec_ok, Found, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by scalar_tac, hlo_lt, fun j hj hj' => hhi_gt j hj (by scalar_tac)⟩
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

theorem sortedSet_find_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (s : SortedSet K) (k : K) (h : SetInv bk s) :
    SortedSet.find inst s k ⦃ r => Found bk (bk k) s.val r ⦄ := by
  unfold SortedSet.find
  exact sortedSet_find_loop_spec inst bk hkey s k h 0#usize _ (by simp) (by simp)
    (fun j _ hj => by simp at hj) (fun j hj hj' => by simp at hj'; omega)

/-- `SortedSet::contains s k` is the set's membership test. -/
theorem sortedSet_contains_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (s : SortedSet K) (k : K) (h : SetInv bk s) :
    SortedSet.contains inst s k ⦃ r => r = (sortedSet bk s).contains (bk k) ⦄ := by
  unfold SortedSet.contains
  step with sortedSet_find_spec inst bk hkey s k h as ⟨found, i, hf⟩
  unfold Found at hf
  have hmem : (sortedSet bk s).contains (bk k) = (s.val.map bk).contains (bk k) := by
    unfold sortedSet
    rw [Std.ExtTreeSet.contains_ofList]
  rw [hmem]
  split at hf
  · obtain ⟨hi, hk⟩ := hf
    have hf : found = true := by simpa using ‹(found, i).1 = true›
    simp only [hf]
    symm
    rw [List.contains_iff_mem]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hi, hk⟩
  · have hf' : found = false := by simpa using ‹¬(found, i).1 = true›
    simp only [hf']
    symm
    simp only [List.contains_eq_any_beq, List.any_eq_false, List.mem_map, beq_iff_eq]
    rintro _ ⟨x, hx, rfl⟩ heq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rcases Nat.lt_or_ge j i.val with hji | hji
    · have := hf.2.1 j hj hji; rw [heq] at this; simp at this
    · have := hf.2.2 j hj hji; rw [heq] at this; simp at this

/-- The keys of a map's entry list are pairwise distinct (from the invariant). -/
theorem distinct_of_inv (bk : K → K') (bv : V → V') (m : SortedMap K V) (h : MapInv bk m) :
    (m.val.map (entry bk bv)).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  have : (m.val.map (entry bk bv)).Pairwise (fun a b => compare a.1 b.1 = .lt) := by
    have h' : Asc ((m.val.map (entry bk bv)).map Prod.fst) := by rw [map_entry_fst]; exact h
    exact List.pairwise_map.mp h'
  exact this.imp (fun {a b} hab heq => by rw [heq] at hab; simp at hab)

/-- A key the search found: the map holds the found entry's value there. -/
theorem sortedMap_getElem?_of_found (bk : K → K') (bv : V → V') (m : SortedMap K V)
    (h : MapInv bk m) (k : K) (i : Nat) (hi : i < m.val.length) (hk : bk m.val[i].key = bk k) :
    (sortedMap bk bv m)[bk k]? = some (bv m.val[i].value) := by
  unfold sortedMap
  refine Std.ExtTreeMap.getElem?_ofList_of_mem (k := bk m.val[i].key) (by rw [hk]; exact
    Std.ReflCmp.compare_self) (distinct_of_inv bk bv m h) ?_
  exact List.mem_map.mpr ⟨m.val[i], List.getElem_mem hi, rfl⟩

/-- A key the search did not find: the map holds nothing there. -/
theorem sortedMap_getElem?_of_not_found (bk : K → K') (bv : V → V') (m : SortedMap K V) (k : K)
    (i : Nat) (hlt : ∀ j (hj : j < m.val.length), j < i → compare (bk m.val[j].key) (bk k) = .lt)
    (hgt : ∀ j (hj : j < m.val.length), i ≤ j → compare (bk m.val[j].key) (bk k) = .gt) :
    (sortedMap bk bv m)[bk k]? = none := by
  unfold sortedMap
  apply Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false
  rw [map_entry_fst]
  simp only [List.contains_eq_any_beq, List.any_eq_false, List.mem_map, beq_iff_eq]
  rintro _ ⟨x, hx, rfl⟩ heq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rcases Nat.lt_or_ge j i with hji | hji
  · have := hlt j hj hji; rw [heq] at this; simp at this
  · have := hgt j hj hji; rw [heq] at this; simp at this

/-- `SortedMap::get m k` is the map's lookup `m[k]?`. -/
theorem sortedMap_get_spec (inst : Key K) (bk : K → K') (bv : V → V') (hkey : KeyRefines inst bk)
    (m : SortedMap K V) (k : K) (h : MapInv bk m) :
    SortedMap.get inst m k ⦃ r => r.map bv = (sortedMap bk bv m)[bk k]? ⦄ := by
  unfold SortedMap.get
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  split
  · simp only [↓reduceIte, *] at hf
    obtain ⟨hi, hk⟩ := hf
    step*
    rw [sortedMap_getElem?_of_found bk bv m h k i.val hi hk, e_post]; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, *] at hf
    simp only [WP.spec_ok, Option.map_none]
    rw [sortedMap_getElem?_of_not_found bk bv m k i.val hf.2.1 hf.2.2]

/-- `SortedMap::contains m k` says whether the map holds a value at `k`. -/
theorem sortedMap_contains_spec (inst : Key K) (bk : K → K') (bv : V → V')
    (hkey : KeyRefines inst bk) (m : SortedMap K V) (k : K) (h : MapInv bk m) :
    SortedMap.contains inst m k ⦃ r => r = (sortedMap bk bv m).contains (bk k) ⦄ := by
  unfold SortedMap.contains
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  rw [Std.ExtTreeMap.contains_eq_isSome_getElem?]
  split at hf
  · obtain ⟨hi, hk⟩ := hf
    simp_all [sortedMap_getElem?_of_found bk bv m h k i.val hi hk]
  · simp_all [sortedMap_getElem?_of_not_found bk bv m k i.val hf.2.1 hf.2.2]

/-! ## Insertion -/

theorem insertIdx_eq_take_drop {γ : Type} (l : List γ) (i : Nat) (x : γ) (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil => simp at h; subst h; simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ n => simp [List.insertIdx_succ_cons, ih n (by simp at h; omega)]

/-- The key list after inserting a new entry at the position the search returned. -/
theorem mapInv_insert_new (bk : K → K') (l : List (Entry K V)) (k : K) (v : V) (i : Nat)
    (h : Asc (l.map (fun e => bk e.key))) (hi : i ≤ l.length)
    (hlt : ∀ j (hj : j < l.length), j < i → compare (bk l[j].key) (bk k) = .lt)
    (hgt : ∀ j (hj : j < l.length), i ≤ j → compare (bk l[j].key) (bk k) = .gt) :
    Asc ((l.take i ++ {key := k, value := v} :: l.drop i).map (fun e => bk e.key)) := by
  rw [List.map_append, List.map_cons, List.map_take, List.map_drop]
  apply asc_insert_middle _ i _ h
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take, List.length_map] at hj
    simpa using hlt j (by omega) (by omega)
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_drop, List.length_map] at hj
    have := hgt (i + j) (by omega) (by omega)
    rw [Std.OrientedCmp.gt_iff_lt] at this
    simpa using this

/-- The entries after inserting a new entry: it, and the old ones (none of which has its key). -/
theorem entries_insert_new (bk : K → K') (bv : V → V') (l : List (Entry K V)) (k : K) (v : V)
    (i : Nat) (hi : i ≤ l.length)
    (hlt : ∀ j (hj : j < l.length), j < i → compare (bk l[j].key) (bk k) = .lt)
    (hgt : ∀ j (hj : j < l.length), i ≤ j → compare (bk l[j].key) (bk k) = .gt)
    (k' : K') (w : V') :
    (k', w) ∈ (l.take i ++ {key := k, value := v} :: l.drop i).map (entry bk bv) ↔
      (k' = bk k ∧ w = bv v) ∨ (k' ≠ bk k ∧ (k', w) ∈ l.map (entry bk bv)) := by
  rw [← insertIdx_eq_take_drop l i _ hi, List.mem_map]
  constructor
  · rintro ⟨e, he, hew⟩
    rcases (List.mem_insertIdx hi).mp he with rfl | he
    · left; simp only [entry, Prod.mk.injEq] at hew; exact ⟨hew.1.symm, hew.2.symm⟩
    · right
      refine ⟨?_, List.mem_map.mpr ⟨e, he, hew⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      simp only [entry, Prod.mk.injEq] at hew
      rw [← hew.1]
      intro heq
      rcases Nat.lt_or_ge j i with hji | hji
      · have := hlt j hj hji; rw [heq] at this; simp at this
      · have := hgt j hj hji; rw [heq] at this; simp at this
  · rintro (⟨rfl, rfl⟩ | ⟨_, hm⟩)
    · exact ⟨_, (List.mem_insertIdx hi).mpr (Or.inl rfl), rfl⟩
    · obtain ⟨e, he, hew⟩ := List.mem_map.mp hm
      exact ⟨e, (List.mem_insertIdx hi).mpr (Or.inr he), hew⟩

/-- The entries after replacing the value of entry `i`, whose key is `k`: `k ↦ v`, and the old ones
    at other keys. -/
theorem entries_replace (bk : K → K') (bv : V → V') (l : List (Entry K V)) (k : K) (v : V)
    (i : Nat) (hi : i < l.length) (hk : bk l[i].key = bk k) (h : Asc (l.map (fun e => bk e.key)))
    (k' : K') (w : V') :
    (k', w) ∈ (l.set i {l[i] with value := v}).map (entry bk bv) ↔
      (k' = bk k ∧ w = bv v) ∨ (k' ≠ bk k ∧ (k', w) ∈ l.map (entry bk bv)) := by
  rw [List.mem_map, List.mem_map]
  constructor
  · rintro ⟨e, he, hew⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    rw [List.length_set] at hj
    rw [List.getElem_set] at hje
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte] at hje; subst hje
      simp only [entry, Prod.mk.injEq] at hew
      left; exact ⟨hew.1.symm.trans hk, hew.2.symm⟩
    · simp only [hij, ↓reduceIte] at hje; subst hje
      right
      refine ⟨?_, ⟨l[j], List.getElem_mem hj, hew⟩⟩
      simp only [entry, Prod.mk.injEq] at hew
      rw [← hew.1, ← hk]
      intro heq
      rcases Nat.lt_or_gt_of_ne hij with hl | hl
      · have := asc_getElem_lt (fun x : Entry K V => bk x.key) l h hl hj
        rw [heq] at this; simp at this
      · have := asc_getElem_lt (fun x : Entry K V => bk x.key) l h hl hi
        rw [heq] at this; simp at this
  · rintro (⟨rfl, rfl⟩ | ⟨hne, ⟨e, he, hew⟩⟩)
    · refine ⟨_, List.mem_iff_getElem.mpr ⟨i, by simpa using hi, List.getElem_set_self _⟩, ?_⟩
      simp [entry, hk]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hij : i ≠ j := by
        rintro rfl
        simp only [entry, Prod.mk.injEq] at hew
        exact hne (hew.1.symm.trans hk)
      refine ⟨l[j], List.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩, hew⟩
      rw [List.getElem_set]; simp [hij]

/-- Closing an insertion: a new entry list with ascending keys and the entries of `insert`. -/
theorem sortedMap_insert_of_entries (bk : K → K') (bv : V → V') (m m' : SortedMap K V) (k : K) (v : V)
    (h : MapInv bk m) (h' : MapInv bk m')
    (hmem : ∀ k' w, (k', w) ∈ m'.val.map (entry bk bv) ↔
      (k' = bk k ∧ w = bv v) ∨ (k' ≠ bk k ∧ (k', w) ∈ m.val.map (entry bk bv))) :
    sortedMap bk bv m' = (sortedMap bk bv m).insert (bk k) (bv v) ∧ MapInv bk m' := by
  refine ⟨ofList_eq_of_mem_iff _ (by rw [map_entry_fst]; exact h') _ ?_, h'⟩
  intro k' w
  rw [getElem?_insert_eq_some_iff, hmem, sortedMap,
    getElem?_ofList_eq_some_iff _ (by rw [map_entry_fst]; exact h)]

/-- `SortedMap::insert m k v` is the map's `insert (k, v)` (replacing any value at `k`), and keeps the
    invariant. `hcap`: the map has fewer than `usize::MAX` entries, so the vector can grow. -/
theorem sortedMap_insert_spec (inst : Key K) (bk : K → K') (bv : V → V')
    (hkey : KeyRefines inst bk) (m : SortedMap K V) (k : K) (v : V) (h : MapInv bk m)
    (hcap : m.val.length < Usize.max) :
    SortedMap.insert inst m k v ⦃ m' =>
      sortedMap bk bv m' = (sortedMap bk bv m).insert (bk k) (bv v) ∧ MapInv bk m' ⦄ := by
  unfold SortedMap.insert
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  have hL : Asc ((m.val.map (entry bk bv)).map Prod.fst) := by rw [map_entry_fst]; exact h
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, hk⟩ := hf
    step*
    have hset : (index_mut_back { key := e.key, value := v }).val =
        m.val.set i.val {m.val[i.val] with value := v} := by
      rw [index_mut_back_post, e_post]; simp [alloc.vec.Vec.set]
    have hkeys : (index_mut_back { key := e.key, value := v }).val.map (fun x => bk x.key) =
        m.val.map (fun x => bk x.key) := by
      rw [hset, List.map_set]
      have : bk m.val[i.val].key = (m.val.map (fun x => bk x.key))[i.val]'(by simpa using hi) := by
        simp
      simp only [this, List.set_getElem_self]
    refine sortedMap_insert_of_entries bk bv m _ k v h (by unfold MapInv; rw [hkeys]; exact h) ?_
    intro k' w
    rw [hset]
    exact entries_replace bk bv m.val k v i.val hi hk h k' w
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨hi, hlt, hgt⟩ := hf
    step*
    · have hv : v1.val = m.val.take i.val ++ {key := k, value := v} :: m.val.drop i.val := by
        have : i.val = m.val.length := by scalar_tac
        rw [v1_post, this]; simp
      refine sortedMap_insert_of_entries bk bv m _ k v h ?_ ?_
      · unfold MapInv; rw [hv]; exact mapInv_insert_new bk m.val k v i.val h hi hlt hgt
      · intro k' w; rw [hv]; exact entries_insert_new bk bv m.val k v i.val hi hlt hgt k' w
    · have hv : v1.val = m.val.take i.val ++ {key := k, value := v} :: m.val.drop i.val := by
        rw [v1_post, insertIdx_eq_take_drop _ _ _ hi]
      refine sortedMap_insert_of_entries bk bv m _ k v h ?_ ?_
      · unfold MapInv; rw [hv]; exact mapInv_insert_new bk m.val k v i.val h hi hlt hgt
      · intro k' w; rw [hv]; exact entries_insert_new bk bv m.val k v i.val hi hlt hgt k' w

/-- `SortedMap::get_mut m k`: the value at `k` (one of the map's values), and a write-back that
    replaces it. Writing `some v'` back is the map's `insert (k, v')`, keeps the invariant, and every
    entry afterwards is an old one or holds `v'`; with no value at `k` the write-back returns `m`. -/
theorem sortedMap_get_mut_spec (inst : Key K) (bk : K → K') (bv : V → V')
    (hkey : KeyRefines inst bk) (m : SortedMap K V) (k : K) (h : MapInv bk m) :
    SortedMap.get_mut inst m k ⦃ r =>
      r.1.map bv = (sortedMap bk bv m)[bk k]? ∧
      (∀ v, r.1 = some v → ∃ e ∈ m.val, e.value = v) ∧
      (∀ v', r.1.isSome → (sortedMap bk bv (r.2 (some v')) = (sortedMap bk bv m).insert (bk k) (bv v') ∧
        MapInv bk (r.2 (some v'))) ∧ ∀ e ∈ (r.2 (some v')).val, e ∈ m.val ∨ e.value = v') ∧
      (r.1 = none → ∀ o, r.2 o = m) ⦄ := by
  unfold SortedMap.get_mut
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, hk⟩ := hf
    step*
    have hset : ∀ v : V, (index_mut_back { e with value := v }).val =
        m.val.set i.val {m.val[i.val] with value := v} := by
      intro v; rw [index_mut_back_post, e_post]; simp [alloc.vec.Vec.set]
    have hkeys : ∀ v' : V, (index_mut_back { e with value := v' }).val.map (fun x => bk x.key) =
        m.val.map (fun x => bk x.key) := by
      intro v'
      rw [hset, List.map_set]
      have : bk m.val[i.val].key = (m.val.map (fun x => bk x.key))[i.val]'(by simpa using hi) := by
        simp
      simp only [this, List.set_getElem_self]
    have hins : ∀ v' : V, sortedMap bk bv (index_mut_back { e with value := v' }) =
        (sortedMap bk bv m).insert (bk k) (bv v') ∧ MapInv bk (index_mut_back { e with value := v' }) :=
      fun v' => sortedMap_insert_of_entries bk bv m _ k v' h (by unfold MapInv; rw [hkeys]; exact h)
        (fun k' w => by rw [hset]; exact entries_replace bk bv m.val k v' i.val hi hk h k' w)
    have hmem : ∀ v' : V, ∀ x ∈ (index_mut_back { e with value := v' }).val, x ∈ m.val ∨ x.value = v' := by
      intro v' x hx
      rw [hset] at hx
      rcases List.mem_or_eq_of_mem_set hx with hm | he
      · exact Or.inl hm
      · exact Or.inr (by rw [he])
    have hget : (sortedMap bk bv m)[bk k]? = some (bv e.value) := by
      rw [sortedMap_getElem?_of_found bk bv m h k i.val hi hk, e_post]
    refine ⟨by simp [hget], ?_, fun v' _ => ⟨(hins v').1, (hins v').2, hmem v'⟩, by simp⟩
    intro v hv
    simp only [Option.some.injEq] at hv
    exact ⟨m.val[i.val], List.getElem_mem hi, by rw [← hv, e_post]⟩
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨hi, hlt, hgt⟩ := hf
    simp only [WP.spec_ok, Option.map_none, Option.isSome_none, Bool.false_eq_true,
      IsEmpty.forall_iff, implies_true, true_and, and_true, forall_const]
    refine ⟨?_, by simp⟩
    rw [sortedMap_getElem?_of_not_found bk bv m k i.val hlt hgt]

/-- Closing a set insertion: a strictly ascending new list holding `k` and the old members. -/
theorem sortedSet_insert_of_mem (bk : K → K') (s s' : SortedSet K) (k : K) (h' : SetInv bk s')
    (hmem : ∀ x, x ∈ s'.val.map bk ↔ x = bk k ∨ x ∈ s.val.map bk) :
    sortedSet bk s' = (sortedSet bk s).insert (bk k) ∧ SetInv bk s' := by
  refine ⟨set_ofList_eq_of_mem_iff _ h' _ ?_, h'⟩
  intro x
  rw [Std.ExtTreeSet.mem_insert, hmem, sortedSet, Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]
  constructor
  · rintro (hc | hm)
    · exact Or.inl (Std.LawfulEqCmp.eq_of_compare hc).symm
    · exact Or.inr hm
  · rintro (rfl | hm)
    · exact Or.inl Std.ReflCmp.compare_self
    · exact Or.inr hm

/-- `SortedSet::insert s k` is the set's `insert k`, and keeps the invariant. `hcap`: the set has
    fewer than `usize::MAX` elements. -/
theorem sortedSet_insert_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (s : SortedSet K) (k : K) (h : SetInv bk s) (hcap : s.val.length < Usize.max) :
    SortedSet.insert inst s k ⦃ s' =>
      sortedSet bk s' = (sortedSet bk s).insert (bk k) ∧ SetInv bk s' ⦄ := by
  unfold SortedSet.insert
  step with sortedSet_find_spec inst bk hkey s k h as ⟨found, i, hf⟩
  unfold Found at hf
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, hk⟩ := hf
    simp only [WP.spec_ok]
    refine sortedSet_insert_of_mem bk s s k h ?_
    intro x
    constructor
    · exact Or.inr
    · rintro (rfl | hm)
      · rw [← hk]; exact List.mem_map_of_mem (List.getElem_mem hi)
      · exact hm
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨hi, hlt, hgt⟩ := hf
    have hnot : bk k ∉ s.val.map bk := by
      intro hm
      obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rcases Nat.lt_or_ge j i.val with hji | hji
      · have := hlt j hj hji; rw [hyk] at this; simp at this
      · have := hgt j hj hji; rw [hyk] at this; simp at this
    have hasc : Asc ((s.val.take i.val ++ k :: s.val.drop i.val).map bk) := by
      rw [List.map_append, List.map_cons, List.map_take, List.map_drop]
      apply asc_insert_middle _ i.val _ h
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        simp only [List.length_take, List.length_map] at hj
        simpa using hlt j (by omega) (by omega)
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        simp only [List.length_drop, List.length_map] at hj
        have := hgt (i.val + j) (by omega) (by omega)
        rw [Std.OrientedCmp.gt_iff_lt] at this
        simpa using this
    have hmem : ∀ x, x ∈ (s.val.take i.val ++ k :: s.val.drop i.val).map bk ↔
        x = bk k ∨ x ∈ s.val.map bk := by
      intro x
      rw [← insertIdx_eq_take_drop _ _ _ hi, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases (List.mem_insertIdx hi).mp hy with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hy, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨k, (List.mem_insertIdx hi).mpr (Or.inl rfl), rfl⟩
        · exact ⟨y, (List.mem_insertIdx hi).mpr (Or.inr hy), rfl⟩
    step*
    · have hv : v.val = s.val.take i.val ++ k :: s.val.drop i.val := by
        have : i.val = s.val.length := by scalar_tac
        rw [v_post, this]; simp
      exact sortedSet_insert_of_mem bk s v k (by unfold SetInv; rw [hv]; exact hasc)
        (by rw [hv]; exact hmem)
    · have hv : v.val = s.val.take i.val ++ k :: s.val.drop i.val := by
        rw [v_post, insertIdx_eq_take_drop _ _ _ hi]
      exact sortedSet_insert_of_mem bk s v k (by unfold SetInv; rw [hv]; exact hasc)
        (by rw [hv]; exact hmem)

/-! ## Removal -/

/-- `Slice::swap` exchanges two elements (Aeneas's own spec needs `Inhabited`). -/
theorem slice_swap_spec {T : Type} (s : Slice T) (a b : Usize) (ha : a.val < s.val.length)
    (hb : b.val < s.val.length) :
    core.slice.Slice.swap s a b ⦃ s' =>
      s'.val = (s.val.set a.val s.val[b.val]).set b.val s.val[a.val] ⦄ := by
  unfold core.slice.Slice.swap
  step as ⟨av, hav⟩
  step as ⟨bv, hbv⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  rw [hs2, hs1, Slice.set_val_eq, Slice.set_val_eq, hav, hbv]

/-- Swapping element `j` with `j + 1`, then moving `j + 1` to the end, moves `j` to the end. -/
theorem eraseIdx_swap {T : Type} (w : List T) (j : Nat) (hj : j + 1 < w.length) :
    ((w.set j w[j + 1]).set (j + 1) w[j]).eraseIdx (j + 1) ++
      [((w.set j w[j + 1]).set (j + 1) w[j])[j + 1]'(by simp; omega)] =
    w.eraseIdx j ++ [w[j]] := by
  congr 1
  · apply List.ext_getElem
    · simp [List.length_eraseIdx, hj, show j < w.length by omega]
    · intro p h1 h2
      simp only [List.length_eraseIdx, List.length_set] at h1 h2
      rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
      by_cases hp : p < j
      · simp [hp, show p < j + 1 by omega, show j ≠ p by omega,
          show j + 1 ≠ p by omega]
      · by_cases hpj : p = j
        · subst hpj; simp
        · simp [hp, show ¬ p < j + 1 by omega, show j ≠ p by omega,
            show j ≠ p + 1 by omega]
  · simp

theorem eraseIdx_last_append {T : Type} (w : List T) (j : Nat) (hj : j < w.length)
    (hj' : w.length ≤ j + 1) : w.eraseIdx j ++ [w[j]] = w := by
  have : j = w.length - 1 := by omega
  subst this
  have hne : w ≠ [] := by rintro rfl; simp at hj
  have := List.dropLast_append_getLast hne
  rw [List.getLast_eq_getElem] at this
  rwa [List.eraseIdx_length_sub_one]

/-- Loop of `SortedMap::remove`: adjacent swaps move entry `j` to the end, the others in order. -/
theorem sortedMap_remove_loop_spec (v : alloc.vec.Vec (Entry K V)) (n j : Usize)
    (hn : n.val = v.val.length) (hj : j.val < n.val) :
    SortedMap.remove_loop v n j ⦃ r => r.val = v.val.eraseIdx j.val ++ [v.val[j.val]] ⦄ := by
  unfold SortedMap.remove_loop
  step as ⟨i, hi⟩
  split
  · simp only [lift, alloc.vec.Vec.deref_mut]
    have hsv : v.slice.val = v.val := rfl
    step with slice_swap_spec v.slice j i (by rw [hsv]; omega) (by rw [hsv]; scalar_tac) as ⟨s1, hs1⟩
    have hlen : ({ slice := s1 } : alloc.vec.Vec (Entry K V)).val = s1.val := rfl
    step with sortedMap_remove_loop_spec _ n i (by rw [hlen, hs1]; simp [hsv]; omega)
      (by scalar_tac) as ⟨r, hr⟩
    rw [hr]
    have := eraseIdx_swap v.val j.val (by scalar_tac)
    simp only [hlen, hs1, hsv, hi]
    exact this
  · simp only [WP.spec_ok]
    exact (eraseIdx_last_append v.val j.val (by omega) (by scalar_tac)).symm
termination_by n.val - j.val
decreasing_by scalar_decr_tac

/-- Loop of `SortedSet::remove`: adjacent swaps move entry `j` to the end, the others in order. -/
theorem sortedSet_remove_loop_spec (v : alloc.vec.Vec K) (n j : Usize)
    (hn : n.val = v.val.length) (hj : j.val < n.val) :
    SortedSet.remove_loop v n j ⦃ r => r.val = v.val.eraseIdx j.val ++ [v.val[j.val]] ⦄ := by
  unfold SortedSet.remove_loop
  step as ⟨i, hi⟩
  split
  · simp only [lift, alloc.vec.Vec.deref_mut]
    have hsv : v.slice.val = v.val := rfl
    step with slice_swap_spec v.slice j i (by rw [hsv]; omega) (by rw [hsv]; scalar_tac) as ⟨s1, hs1⟩
    have hlen : ({ slice := s1 } : alloc.vec.Vec K).val = s1.val := rfl
    step with sortedSet_remove_loop_spec _ n i (by rw [hlen, hs1]; simp [hsv]; omega)
      (by scalar_tac) as ⟨r, hr⟩
    rw [hr]
    have := eraseIdx_swap v.val j.val (by scalar_tac)
    simp only [hlen, hs1, hsv, hi]
    exact this
  · simp only [WP.spec_ok]
    exact (eraseIdx_last_append v.val j.val (by omega) (by scalar_tac)).symm
termination_by n.val - j.val
decreasing_by scalar_decr_tac

/-- Removing the entry the search found leaves the others: its key is gone. -/
theorem entries_erase (bk : K → K') (bv : V → V') (l : List (Entry K V)) (k : K) (i : Nat)
    (hi : i < l.length) (hk : bk l[i].key = bk k) (h : Asc (l.map (fun e => bk e.key)))
    (k' : K') (w : V') :
    (k', w) ∈ (l.eraseIdx i).map (entry bk bv) ↔ k' ≠ bk k ∧ (k', w) ∈ l.map (entry bk bv) := by
  rw [List.mem_map, List.mem_map]
  constructor
  · rintro ⟨e, he, hew⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    rw [List.length_eraseIdx_of_lt hi] at hj
    rw [List.getElem_eraseIdx] at hje
    subst hje
    simp only [entry, Prod.mk.injEq] at hew
    split at hew
    · refine ⟨?_, ⟨l[j], List.getElem_mem _, by simp [entry, hew.1, hew.2]⟩⟩
      rw [← hew.1, ← hk]; intro heq
      have := asc_getElem_lt (fun x : Entry K V => bk x.key) l h (by assumption) hi
      rw [heq] at this; simp at this
    · refine ⟨?_, ⟨l[j + 1], List.getElem_mem _, by simp [entry, hew.1, hew.2]⟩⟩
      rw [← hew.1, ← hk]; intro heq
      have := asc_getElem_lt (fun x : Entry K V => bk x.key) l h (show i < j + 1 by omega) (by omega)
      rw [heq] at this; simp at this
  · rintro ⟨hne, ⟨e, he, hew⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hij : j ≠ i := by
      rintro rfl; simp only [entry, Prod.mk.injEq] at hew; exact hne (hew.1.symm.trans hk)
    refine ⟨l[j], ?_, hew⟩
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_eraseIdx_of_lt hi]; omega,
        by rw [List.getElem_eraseIdx]; simp [hl]⟩
    · refine List.mem_iff_getElem.mpr ⟨j - 1, by rw [List.length_eraseIdx_of_lt hi]; omega, ?_⟩
      rw [List.getElem_eraseIdx]; simp [show ¬ j - 1 < i by omega, show j - 1 + 1 = j by omega]

/-- Closing a removal: a new entry list with ascending keys and the entries of `erase`. -/
theorem sortedMap_erase_of_entries (bk : K → K') (bv : V → V') (m m' : SortedMap K V) (k : K)
    (h : MapInv bk m) (h' : MapInv bk m')
    (hmem : ∀ k' w, (k', w) ∈ m'.val.map (entry bk bv) ↔
      k' ≠ bk k ∧ (k', w) ∈ m.val.map (entry bk bv)) :
    sortedMap bk bv m' = (sortedMap bk bv m).erase (bk k) ∧ MapInv bk m' := by
  refine ⟨ofList_eq_of_mem_iff _ (by rw [map_entry_fst]; exact h') _ ?_, h'⟩
  intro k' w
  rw [getElem?_erase_eq_some_iff, hmem, sortedMap,
    getElem?_ofList_eq_some_iff _ (by rw [map_entry_fst]; exact h)]

theorem resize_shrink {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (n : Usize)
    (x : T) (h : n.val < v.val.length) :
    alloc.vec.Vec.resize inst v n x ⦃ r => r.val = v.val.take n.val ⦄ := by
  have h' : n.val < v.length := h
  simp only [alloc.vec.Vec.resize, h', ↓reduceIte, WP.spec_ok]
  simp [List.resize, show n.val - v.val.length = 0 by omega]

/-- `SortedMap::remove m k` is the map's `erase k`, keeps the invariant, and returns whether `k` was
    present. `hc`: the value type's `clone` does not fail (it makes a placeholder that is dropped). -/
theorem sortedMap_remove_spec (inst : Key K) (bk : K → K') (bv : V → V')
    (hkey : KeyRefines inst bk) (cv : core.clone.Clone V) (hc : CloneTotal cv)
    (m : SortedMap K V) (k : K) (h : MapInv bk m) :
    SortedMap.remove inst cv m k ⦃ r => r.1 = (sortedMap bk bv m).contains (bk k) ∧
      sortedMap bk bv r.2 = (sortedMap bk bv m).erase (bk k) ∧ MapInv bk r.2 ⦄ := by
  unfold SortedMap.remove
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  have hcont := sortedMap_contains_spec inst bk bv hkey m k h
  unfold Found at hf
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, hk⟩ := hf
    step with sortedMap_remove_loop_spec m (alloc.vec.Vec.len m) i (by simp) (by scalar_tac)
      as ⟨v, hv⟩
    have hvl : v.val.length = m.val.length := by rw [hv]; simp [List.length_eraseIdx_of_lt hi]; omega
    step as ⟨e, he⟩
    simp only [Entry.Insts.CoreCloneClone.clone]
    step with hc e.value as ⟨y⟩
    step as ⟨i1, hi1⟩
    have hlenm : (alloc.vec.Vec.len m).val = m.val.length := by simp
    step with resize_shrink _ v i1 _ (by rw [hvl]; omega) as ⟨v1, hv1⟩
    have hv1' : v1.val = m.val.eraseIdx i.val := by
      have hi1' : i1.val = (m.val.eraseIdx i.val).length := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      rw [hv1, hv, hi1', List.take_left' rfl]
    have hinv' : MapInv bk v1 := by
      unfold MapInv; rw [hv1']
      exact h.sublist ((List.eraseIdx_sublist _ _).map _)
    refine ⟨?_, sortedMap_erase_of_entries bk bv m v1 k h hinv' ?_⟩
    · rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, sortedMap_getElem?_of_found bk bv m h k i.val hi hk]
      rfl
    · intro k' w; rw [hv1']; exact entries_erase bk bv m.val k i.val hi hk h k' w
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨hi, hlt, hgt⟩ := hf
    simp only [WP.spec_ok]
    have hnone := sortedMap_getElem?_of_not_found bk bv m k i.val hlt hgt
    refine ⟨?_, sortedMap_erase_of_entries bk bv m m k h h ?_⟩
    · rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, hnone]; rfl
    · intro k' w
      constructor
      · intro hm
        refine ⟨?_, hm⟩
        rintro rfl
        have := (getElem?_ofList_eq_some_iff _ (by rw [map_entry_fst]; exact h) (bk k) w).mpr hm
        unfold sortedMap at hnone
        rw [hnone] at this; cases this
      · exact fun h => h.2

/-- `SortedSet::remove s k` is the set's `erase k`, keeps the invariant, and returns whether `k` was
    present. (The placeholder is a copied key: no hypothesis.) -/
theorem sortedSet_remove_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (s : SortedSet K) (k : K) (h : SetInv bk s) :
    SortedSet.remove inst s k ⦃ r => r.1 = (sortedSet bk s).contains (bk k) ∧
      sortedSet bk r.2 = (sortedSet bk s).erase (bk k) ∧ SetInv bk r.2 ⦄ := by
  unfold SortedSet.remove
  step with sortedSet_find_spec inst bk hkey s k h as ⟨found, i, hf⟩
  have hcontains : (sortedSet bk s).contains (bk k) = (s.val.map bk).contains (bk k) := by
    unfold sortedSet; rw [Std.ExtTreeSet.contains_ofList]
  have herase : ∀ s' : SortedSet K, SetInv bk s' →
      (∀ x, x ∈ s'.val.map bk ↔ x ≠ bk k ∧ x ∈ s.val.map bk) →
      sortedSet bk s' = (sortedSet bk s).erase (bk k) := by
    intro s' h' hm
    refine set_ofList_eq_of_mem_iff _ h' _ ?_
    intro x
    rw [Std.ExtTreeSet.mem_erase, hm, sortedSet, Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]
    constructor
    · rintro ⟨hc, hx⟩; exact ⟨fun he => hc (by rw [he]; exact Std.ReflCmp.compare_self), hx⟩
    · rintro ⟨hne, hx⟩; exact ⟨fun hc => hne (Std.LawfulEqCmp.eq_of_compare hc).symm, hx⟩
  unfold Found at hf
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, hk⟩ := hf
    step with sortedSet_remove_loop_spec s (alloc.vec.Vec.len s) i (by simp) (by scalar_tac)
      as ⟨v, hv⟩
    have hvl : v.val.length = s.val.length := by rw [hv]; simp [List.length_eraseIdx_of_lt hi]; omega
    step as ⟨e, he⟩
    step as ⟨i1, hi1⟩
    have hlenm : (alloc.vec.Vec.len s).val = s.val.length := by simp
    step with resize_shrink _ v i1 _ (by rw [hvl]; omega) as ⟨v1, hv1⟩
    have hv1' : v1.val = s.val.eraseIdx i.val := by
      have hi1' : i1.val = (s.val.eraseIdx i.val).length := by
        rw [List.length_eraseIdx_of_lt hi]; omega
      rw [hv1, hv, hi1', List.take_left' rfl]
    have hinv' : SetInv bk v1 := by
      unfold SetInv; rw [hv1']
      exact h.sublist ((List.eraseIdx_sublist _ _).map _)
    refine ⟨?_, herase v1 hinv' ?_, hinv'⟩
    · rw [hcontains]; symm; rw [List.contains_iff_mem, ← hk]
      exact List.mem_map_of_mem (List.getElem_mem hi)
    · intro x
      rw [hv1', List.mem_map, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        rw [List.length_eraseIdx_of_lt hi] at hj
        rw [List.getElem_eraseIdx]
        split
        · refine ⟨?_, ⟨_, List.getElem_mem _, rfl⟩⟩
          rw [← hk]; intro heq
          have := asc_getElem_lt bk s.val h (by assumption) hi
          rw [heq] at this; simp at this
        · refine ⟨?_, ⟨_, List.getElem_mem _, rfl⟩⟩
          rw [← hk]; intro heq
          have := asc_getElem_lt bk s.val h (show i.val < j + 1 by omega) (by omega)
          rw [heq] at this; simp at this
      · rintro ⟨hne, ⟨y, hy, rfl⟩⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hij : j ≠ i.val := by rintro rfl; exact hne hk
        refine ⟨s.val[j], ?_, rfl⟩
        rcases Nat.lt_or_gt_of_ne hij with hl | hl
        · exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_eraseIdx_of_lt hi]; omega,
            by rw [List.getElem_eraseIdx]; simp [hl]⟩
        · refine List.mem_iff_getElem.mpr ⟨j - 1, by rw [List.length_eraseIdx_of_lt hi]; omega, ?_⟩
          rw [List.getElem_eraseIdx]; simp [show ¬ j - 1 < i.val by omega, show j - 1 + 1 = j by omega]
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨hi, hlt, hgt⟩ := hf
    have hnot : bk k ∉ s.val.map bk := by
      intro hm
      obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rcases Nat.lt_or_ge j i.val with hji | hji
      · have := hlt j hj hji; rw [hyk] at this; simp at this
      · have := hgt j hj hji; rw [hyk] at this; simp at this
    simp only [WP.spec_ok]
    refine ⟨?_, herase s h ?_, h⟩
    · rw [hcontains]; symm; simpa [List.contains_iff_mem] using hnot
    · intro x
      constructor
      · intro hx; exact ⟨fun he => hnot (he ▸ hx), hx⟩
      · exact fun h => h.2

/-! ## Observation: size, emptiness, iteration -/

/-- `SortedMap::len` is the map's size. -/
theorem sortedMap_len_spec (inst : Key K) (bk : K → K') (bv : V → V') (m : SortedMap K V)
    (h : MapInv bk m) : SortedMap.len inst m ⦃ n => n.val = (sortedMap bk bv m).size ⦄ := by
  simp only [SortedMap.len, WP.spec_ok, alloc.vec.Vec.len_val]
  rw [← Std.ExtTreeMap.length_toList, sortedMap_toList bk bv m h, List.length_map]

/-- `SortedMap::is_empty` says whether the map is empty. -/
theorem sortedMap_is_empty_spec (inst : Key K) (bk : K → K') (bv : V → V') (m : SortedMap K V)
    (h : MapInv bk m) : SortedMap.is_empty inst m ⦃ b => b = (sortedMap bk bv m).isEmpty ⦄ := by
  simp only [SortedMap.is_empty, WP.spec_ok]
  rw [← Std.ExtTreeMap.isEmpty_toList, sortedMap_toList bk bv m h]
  simp only [List.isEmpty_map]
  cases hm : m.val with
  | nil => simp only [alloc.vec.Vec.len, hm, List.isEmpty_nil, decide_eq_true_eq]; rfl
  | cons x xs =>
    simp only [List.isEmpty_cons, decide_eq_false_iff_not]
    intro heq
    have := congrArg UScalar.val heq
    simp [alloc.vec.Vec.len, hm] at this

/-- `SortedMap::as_slice` lists exactly the map's entries, in jam-lean's order: iterating over it
    is iterating over `toList` (and so over `keys` and `values`). -/
theorem sortedMap_as_slice_spec (inst : Key K) (bk : K → K') (bv : V → V') (m : SortedMap K V)
    (h : MapInv bk m) :
    SortedMap.as_slice inst m ⦃ s => s.val.map (entry bk bv) = (sortedMap bk bv m).toList ⦄ := by
  have hd : (alloc.vec.Vec.deref m).val = m.val := by simp [alloc.vec.Vec.deref]
  simp only [SortedMap.as_slice, WP.spec_ok]
  rw [sortedMap_toList bk bv m h, hd]

/-- `SortedSet::len` is the set's size. -/
theorem sortedSet_len_spec (inst : Key K) (bk : K → K') (s : SortedSet K) (h : SetInv bk s) :
    SortedSet.len inst s ⦃ n => n.val = (sortedSet bk s).size ⦄ := by
  simp only [SortedSet.len, WP.spec_ok, alloc.vec.Vec.len_val]
  rw [← Std.ExtTreeSet.length_toList, sortedSet_toList bk s h, List.length_map]

/-- `SortedSet::is_empty` says whether the set is empty. -/
theorem sortedSet_is_empty_spec (inst : Key K) (bk : K → K') (s : SortedSet K) (h : SetInv bk s) :
    SortedSet.is_empty inst s ⦃ b => b = (sortedSet bk s).isEmpty ⦄ := by
  simp only [SortedSet.is_empty, WP.spec_ok]
  rw [← Std.ExtTreeSet.isEmpty_toList, sortedSet_toList bk s h]
  simp only [List.isEmpty_map]
  cases hm : s.val with
  | nil => simp only [alloc.vec.Vec.len, hm, List.isEmpty_nil, decide_eq_true_eq]; rfl
  | cons x xs =>
    simp only [List.isEmpty_cons, decide_eq_false_iff_not]
    intro heq
    have := congrArg UScalar.val heq
    simp [alloc.vec.Vec.len, hm] at this

/-- `SortedSet::as_slice` lists exactly the set's elements, in jam-lean's order. -/
theorem sortedSet_as_slice_spec (inst : Key K) (bk : K → K') (s : SortedSet K) (h : SetInv bk s) :
    SortedSet.as_slice inst s ⦃ r => r.val.map bk = (sortedSet bk s).toList ⦄ := by
  have hd : (alloc.vec.Vec.deref s).val = s.val := by simp [alloc.vec.Vec.deref]
  simp only [SortedSet.as_slice, WP.spec_ok]
  rw [sortedSet_toList bk s h, hd]

/-! ## Sorting -/

/-- The non-strict order on keys, as a `Bool` relation for `List.merge`/`List.mergeSort`: `x` may
    come before `y` unless `x` is above `y`. -/
def le (bk : K → K') (x y : K) : Bool := compare (bk x) (bk y) != .gt

theorem le_iff_not_lt (bk : K → K') (x y : K) :
    le bk x y = false ↔ compare (bk y) (bk x) = .lt := by
  unfold le
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := bk y)]
  rcases compare (bk x) (bk y) <;> simp [Ordering.swap]

theorem merge_drop_a (bk : K → K') (a b : List K) (i j : Nat) (hi : i < a.length)
    (hj : j < b.length) (h : le bk a[i] b[j] = true) :
    List.merge (a.drop i) (b.drop j) (le bk) = a[i] :: List.merge (a.drop (i + 1)) (b.drop j) (le bk) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons_pos _ _ _ h]

theorem merge_drop_b (bk : K → K') (a b : List K) (i j : Nat) (hi : i < a.length)
    (hj : j < b.length) (h : le bk a[i] b[j] = false) :
    List.merge (a.drop i) (b.drop j) (le bk) = b[j] :: List.merge (a.drop i) (b.drop (j + 1)) (le bk) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons_neg _ _ _ (by simp [h])]

theorem merge_loop0_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (a b : Slice K) (out : alloc.vec.Vec K) (i j : Usize) (hi : i.val ≤ a.val.length)
    (hj : j.val ≤ b.val.length)
    (hcap : out.val.length + (a.val.length - i.val) + (b.val.length - j.val) ≤ Usize.max) :
    merge_loop0 inst a b out i j ⦃ r =>
      r.1.val ++ List.merge (a.val.drop r.2.1.val) (b.val.drop r.2.2.val) (le bk) =
        out.val ++ List.merge (a.val.drop i.val) (b.val.drop j.val) (le bk) ∧
      r.1.val.length + (a.val.length - r.2.1.val) + (b.val.length - r.2.2.val) =
        out.val.length + (a.val.length - i.val) + (b.val.length - j.val) ∧
      r.2.1.val ≤ a.val.length ∧ r.2.2.val ≤ b.val.length ∧
      (r.2.1.val = a.val.length ∨ r.2.2.val = b.val.length) ⦄ := by
  unfold merge_loop0
  have hlt := key_lt_spec inst bk hkey
  step*
  · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
  · have hi' : i.val < a.val.length := by scalar_tac
    have hj' : j.val < b.val.length := by scalar_tac
    have hle : le bk a.val[i.val] b.val[j.val] = false := by
      rw [le_iff_not_lt, ← t_post, ← t1_post]; exact b1_post.mp ‹_›
    refine ⟨?_, ?_, r_post2, r_post3, r_post4⟩
    · rw [r_post, out1_post, j1_post, merge_drop_b bk _ _ _ _ hi' hj' hle, t_post]; simp
    · rw [r_post1, out1_post, j1_post]; simp only [List.length_append, List.length_singleton]; omega
  · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
  · have hi' : i.val < a.val.length := by scalar_tac
    have hj' : j.val < b.val.length := by scalar_tac
    have hle : le bk a.val[i.val] b.val[j.val] = true := by
      have : ¬ le bk a.val[i.val] b.val[j.val] = false := by
        rw [le_iff_not_lt, ← t_post, ← t1_post]; exact fun h => ‹¬b1 = true› (b1_post.mpr h)
      simpa using this
    refine ⟨?_, ?_, r_post2, r_post3, r_post4⟩
    · rw [r_post, out1_post, i3_post, merge_drop_a bk _ _ _ _ hi' hj' hle, t1_post]; simp
    · rw [r_post1, out1_post, i3_post]; simp only [List.length_append, List.length_singleton]; omega
termination_by (a.val.length - i.val) + (b.val.length - j.val)
decreasing_by all_goals scalar_decr_tac

theorem merge_loop1_spec (a : Slice K) (out : alloc.vec.Vec K) (i : Usize)
    (hi : i.val ≤ a.val.length) (hcap : out.val.length + (a.val.length - i.val) ≤ Usize.max) :
    merge_loop1 a out i ⦃ r => r.val = out.val ++ a.val.drop i.val ⦄ := by
  unfold merge_loop1
  step*
  · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
  · have hi' : i.val < a.val.length := by scalar_tac
    rw [r_post, out1_post, i2_post, List.drop_eq_getElem_cons hi', t_post]; simp
  · have : i.val = a.val.length := by scalar_tac
    simp [this]
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

theorem merge_loop2_spec (b : Slice K) (out : alloc.vec.Vec K) (j : Usize)
    (hj : j.val ≤ b.val.length) (hcap : out.val.length + (b.val.length - j.val) ≤ Usize.max) :
    merge_loop2 b out j ⦃ r => r.val = out.val ++ b.val.drop j.val ⦄ := by
  unfold merge_loop2
  step*
  · simp only [out1_post, List.length_append, List.length_singleton]; scalar_tac
  · have hj' : j.val < b.val.length := by scalar_tac
    rw [r_post, out1_post, j1_post, List.drop_eq_getElem_cons hj', t_post]; simp
  · have : j.val = b.val.length := by scalar_tac
    simp [this]
termination_by b.val.length - j.val
decreasing_by scalar_decr_tac

/-- `merge a b` is `List.merge a b` in the non-strict key order. -/
theorem merge_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk) (a b : Slice K)
    (hcap : a.val.length + b.val.length ≤ Usize.max) :
    merge inst a b ⦃ r => r.val = List.merge a.val b.val (le bk) ⦄ := by
  unfold merge
  step with merge_loop0_spec inst bk hkey a b (alloc.vec.Vec.new K) 0#usize 0#usize (by simp)
    (by simp) (by simpa using hcap) as ⟨out, i, j, h1, h2, h3, h4, h5⟩
  step with merge_loop1_spec a out i h3 (by simp at h2; omega) as ⟨out1, h6⟩
  step with merge_loop2_spec b out1 j h4 (by rw [h6]; simp at h2 ⊢; omega) as ⟨out2, h7⟩
  have hn : (alloc.vec.Vec.new K).val = [] := rfl
  rw [hn, List.drop_zero, List.drop_zero, List.nil_append] at h1
  rw [h7, h6, ← h1]
  rcases h5 with h5 | h5
  · simp [h5]
  · simp [h5]

theorem le_trans' (bk : K → K') (x y z : K) (h1 : le bk x y = true) (h2 : le bk y z = true) :
    le bk x z = true := by
  simp only [le, bne_iff_ne, ne_eq] at *
  exact Std.TransCmp.le_trans h1 h2

theorem le_total' (bk : K → K') (x y : K) : (le bk x y || le bk y x) = true := by
  simp only [le, Bool.or_eq_true, bne_iff_ne, ne_eq]
  by_cases h : compare (bk x) (bk y) = .gt
  · right; rw [Std.OrientedCmp.eq_swap (cmp := compare), h]; simp [Ordering.swap]
  · left; exact h

/-- Sorted in the non-strict key order. -/
def Sorted (bk : K → K') (l : List K) : Prop := l.Pairwise (fun x y => le bk x y = true)

theorem take_drop_split (l : List K) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) = (l.drop lo).take (hi - lo) := by
  have : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3; omega

/-- `merge_sort_range v lo hi` is a sorted permutation of `v[lo..hi]`. -/
theorem merge_sort_range_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (v : Slice K) (lo hi : Usize) (hlh : lo.val ≤ hi.val) (hhi : hi.val ≤ v.val.length) :
    merge_sort_range inst v lo hi ⦃ r =>
      r.val.Perm ((v.val.drop lo.val).take (hi.val - lo.val)) ∧ Sorted bk r.val ⦄ := by
  unfold merge_sort_range
  step*
  · have h1 : hi.val - lo.val = 1 := by scalar_tac
    have hlo : lo.val < v.val.length := by scalar_tac
    have hn : (alloc.vec.Vec.new K).val = [] := rfl
    have ht : List.take 1 (List.drop lo.val v.val) = [v.val[lo.val]] := by
      rw [List.drop_eq_getElem_cons hlo, List.take_succ_cons, List.take_zero]
    rw [r_post, hn, h1, ht, t_post]
    simp [Sorted]
  · have h1 : hi.val - lo.val = 0 := by scalar_tac
    have hn : (alloc.vec.Vec.new K).val = [] := rfl
    rw [hn, h1]
    simp [Sorted]
  · have hd : ∀ x : alloc.vec.Vec K, (alloc.vec.Vec.deref x).val = x.val := by
      intro x; simp [alloc.vec.Vec.deref]
    have hla := a_post.length_eq
    have hlb := b_post.length_eq
    simp only [List.length_take, List.length_drop] at hla hlb
    step with merge_spec inst bk hkey a.deref b.deref (by rw [hd, hd]; scalar_tac) as ⟨r, hr⟩
    rw [hr, hd, hd]
    refine ⟨?_, ?_⟩
    · refine (List.merge_perm_append (le := le bk)).trans ((a_post.append b_post).trans ?_)
      rw [take_drop_split _ _ _ _ (by scalar_tac) (by scalar_tac)]
    · exact List.pairwise_merge (le_trans' bk) (le_total' bk) _ _ a_post1 b_post1
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

/-- jam-lean's non-strict order on keys, as a `Bool` relation for `List.mergeSort`. -/
def leK (a b : K') : Bool := compare a b != .gt

theorem leK_antisymm (a b : K') (h1 : leK a b = true) (h2 : leK b a = true) : a = b := by
  simp only [leK, bne_iff_ne, ne_eq] at h1 h2
  apply Std.LawfulEqCmp.eq_of_compare (cmp := compare)
  rcases h : compare a b
  · rw [Std.OrientedCmp.eq_swap (cmp := compare), h] at h2; simp [Ordering.swap] at h2
  · rfl
  · exact absurd h h1

/-- `merge_sort v` is `List.mergeSort` of `v` (in jam-lean's non-strict order on the bridged keys).
    Any sorted permutation would do: in a total order, it is unique. -/
theorem merge_sort_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk) (v : Slice K) :
    merge_sort inst v ⦃ r => r.val.map bk = (v.val.map bk).mergeSort leK ⦄ := by
  unfold merge_sort
  step with merge_sort_range_spec inst bk hkey v 0#usize v.len (by simp) (by simp) as ⟨r, hp, hs⟩
  simp only [List.drop_zero, Slice.len_val, Nat.sub_zero, List.take_length] at hp
  refine List.Perm.eq_of_pairwise (le := fun a b => leK a b = true)
    (fun a b _ _ h1 h2 => leK_antisymm a b h1 h2) ?_ ?_ ?_
  · exact List.pairwise_map.mpr hs
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => le_trans' id a b c h1 h2)
      (fun a b => le_total' id a b) _
  · exact (hp.map bk).trans (List.mergeSort_perm _ _).symm

/-- The invariant of the deduplication loop at index `i` of the sorted `s`: `out` is strictly
    ascending, holds the members of `s[..i]`, and ends with `s[i - 1]`. -/
def DedupInv (bk : K → K') (s out : List K) (i : Nat) : Prop :=
  Asc (out.map bk) ∧ (∀ x, x ∈ out.map bk ↔ x ∈ (s.take i).map bk) ∧ out.length ≤ i ∧
    (∀ (h : 0 < i) (hi : i - 1 < s.length), ∃ hne : out ≠ [], bk (out.getLast hne) = bk s[i - 1])

theorem take_succ_map (bk : K → K') (s : List K) (i : Nat) (hi : i < s.length) :
    (s.take (i + 1)).map bk = (s.take i).map bk ++ [bk s[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append]; rfl

theorem dedupInv_first (bk : K → K') (s out : List K) (i : Nat) (hi : i < s.length)
    (h0 : out = []) (hinv : DedupInv bk s out i) : DedupInv bk s (out ++ [s[i]]) (i + 1) := by
  obtain ⟨_, _, _, hC⟩ := hinv
  have hi0 : i = 0 := by
    by_contra hne
    obtain ⟨hne', _⟩ := hC (by omega) (by omega)
    exact hne' h0
  subst h0 hi0
  refine ⟨by simp [Asc], ?_, by simp, ?_⟩
  · intro x; rw [take_succ_map bk s 0 hi]; simp
  · intro _ _; exact ⟨by simp, by simp⟩

theorem dedupInv_push (bk : K → K') (s out : List K) (i : Nat) (hi : i < s.length)
    (hne : out ≠ []) (hlt : compare (bk (out.getLast hne)) (bk s[i]) = .lt)
    (hinv : DedupInv bk s out i) : DedupInv bk s (out ++ [s[i]]) (i + 1) := by
  obtain ⟨hA, hB, hL, _⟩ := hinv
  refine ⟨?_, ?_, by simp; omega, ?_⟩
  · unfold Asc at hA ⊢
    rw [List.map_append, List.pairwise_append]
    refine ⟨hA, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    -- every element of `out` is at most its last
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    by_cases hyl : y = out.getLast hne
    · rw [hyl]; exact hlt
    · have hdl := List.dropLast_append_getLast hne
      have hy' : y ∈ out.dropLast := by
        rw [← hdl] at hy
        rcases List.mem_append.mp hy with h | h
        · exact h
        · simp at h; exact absurd h hyl
      have hA' := hA
      rw [← hdl, List.map_append, List.pairwise_append] at hA'
      have := hA'.2.2 (bk y) (List.mem_map_of_mem hy') (bk (out.getLast hne)) (by simp)
      exact lt_trans this hlt
  · intro x
    rw [take_succ_map bk s i hi, List.map_append, List.mem_append, List.mem_append, hB]
    simp
  · intro _ _; exact ⟨by simp, by simp⟩

theorem dedupInv_skip (bk : K → K') (s out : List K) (i : Nat) (hi : i < s.length)
    (hs : Sorted bk s) (hne : out ≠ [])
    (hnlt : ¬ compare (bk (out.getLast hne)) (bk s[i]) = .lt)
    (hinv : DedupInv bk s out i) : DedupInv bk s out (i + 1) := by
  obtain ⟨hA, hB, hL, hC⟩ := hinv
  have hi0 : 0 < i := by
    by_contra h0
    have : i = 0 := by omega
    subst this
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil out hne
    have := (hB (bk y)).mp (List.mem_map_of_mem hy)
    simp at this
  obtain ⟨_, hlast⟩ := hC hi0 (by omega)
  -- `s[i-1] ≤ s[i]` (sorted) and not `last < s[i]` with `last = s[i-1]`: they are equal.
  have hle : le bk s[i - 1] s[i] = true := by
    unfold Sorted at hs
    rw [List.pairwise_iff_getElem] at hs
    exact hs (i - 1) i (by omega) hi (by omega)
  have heq : bk s[i] = bk (out.getLast hne) := by
    rw [hlast]
    simp only [le, bne_iff_ne, ne_eq] at hle
    rw [hlast] at hnlt
    rcases hc : compare (bk s[i - 1]) (bk s[i])
    · exact absurd hc hnlt
    · exact (Std.LawfulEqCmp.eq_of_compare (cmp := compare) hc).symm
    · exact absurd hc hle
  refine ⟨hA, ?_, by omega, ?_⟩
  · intro x
    rw [take_succ_map bk s i hi, List.mem_append, ← hB]
    simp only [List.mem_singleton]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | rfl)
      · exact h
      · rw [heq]; exact List.mem_map_of_mem (List.getLast_mem hne)
  · intro _ _; exact ⟨hne, by simp only [Nat.add_sub_cancel]; exact heq.symm⟩

theorem dedupInv_final (bk : K → K') (s out : List K) (hinv : DedupInv bk s out s.length) :
    Asc (out.map bk) ∧ ∀ x, x ∈ out.map bk ↔ x ∈ s.map bk := by
  obtain ⟨hA, hB, _, _⟩ := hinv
  exact ⟨hA, fun x => by rw [hB, List.take_length]⟩

theorem sort_dedup_loop_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (s out : alloc.vec.Vec K) (i : Usize) (hs : Sorted bk s.val) (hi : i.val ≤ s.val.length)
    (hinv : DedupInv bk s.val out.val i.val) :
    sort_dedup_loop inst s out i ⦃ r =>
      Asc (r.val.map bk) ∧ ∀ x, x ∈ r.val.map bk ↔ x ∈ s.val.map bk ⦄ := by
  unfold sort_dedup_loop
  have hlt := key_lt_spec inst bk hkey
  have hinv' := hinv
  dsimp only
  split
  · have hi' : i.val < s.val.length := by scalar_tac
    by_cases h0 : out.len = 0#usize
    · have hnil : out.val = [] := by
        have := congrArg UScalar.val h0; simpa using this
      simp only [h0, ↓reduceIte]
      step*
      rw [out1_post, i3_post, x_post]
      exact dedupInv_first bk s.val out.val i.val hi' hnil hinv'
    · have hne : out.val ≠ [] := by
        intro h; apply h0; apply UScalar.eq_of_val_eq; simp [h]
      simp only [h0, ↓reduceIte]
      step as ⟨i4, hi4, hi4'⟩
      step as ⟨last, hl⟩
      step as ⟨si, hsi⟩
      step with hlt last si as ⟨b, hb_post⟩
      have hlast : last = out.val.getLast hne := by
        rw [hl, List.getLast_eq_getElem]; congr 1
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte]
        step*
        rw [out1_post, i3_post, hsi]
        refine dedupInv_push bk s.val out.val i.val hi' hne ?_ hinv'
        rw [← hlast, ← hsi]; exact hb_post.mp hb
      · simp only [hb, ↓reduceIte, Bool.false_eq_true]
        step*
        rw [i3_post]
        refine dedupInv_skip bk s.val out.val i.val hi' hs hne ?_ hinv'
        rw [← hlast, ← hsi]; exact fun h => hb (hb_post.mpr h)
  · simp only [WP.spec_ok]
    have : i.val = s.val.length := by scalar_tac
    rw [this] at hinv'
    exact dedupInv_final bk s.val out.val hinv'
termination_by s.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem leK_eq_true (a b : K') : leK a b = true ↔ compare a b ≠ .gt := by simp [leK]

/-- `sort_dedup v` is `(v.eraseDups).mergeSort` (on the bridged keys), the form jam-lean uses for
    the ordered set of a sequence (e.g. `JAM.Accumulation`). It is also strictly ascending. -/
theorem sort_dedup_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk) (v : Slice K) :
    sort_dedup inst v ⦃ r => r.val.map bk = (v.val.map bk).eraseDups.mergeSort leK ∧
      Asc (r.val.map bk) ⦄ := by
  unfold sort_dedup
  step with merge_sort_spec inst bk hkey v as ⟨s, hs⟩
  have hsorted : Sorted bk s.val := by
    have := List.pairwise_mergeSort (le := leK) (fun a b c h1 h2 => le_trans' id a b c h1 h2)
      (fun a b => le_total' id a b) (v.val.map bk)
    rw [← hs] at this
    exact List.pairwise_map.mp this
  have hinv0 : DedupInv bk s.val (alloc.vec.Vec.new K).val (0#usize).val := by
    refine ⟨by simp [Asc], by simp, by simp, fun h => absurd h (by simp)⟩
  step with sort_dedup_loop_spec inst bk hkey s _ 0#usize hsorted (by simp) hinv0 as ⟨r, hA, hM⟩
  refine ⟨asc_eq_of_mem_iff hA ?_ ?_, hA⟩
  · apply asc_of_pairwise_le_nodup
    · exact (List.pairwise_mergeSort (fun a b c h1 h2 => le_trans' id a b c h1 h2)
        (fun a b => le_total' id a b) _).imp (fun h => (leK_eq_true _ _).mp h)
    · exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_eraseDups _)
  · intro x
    rw [hM, hs, List.mem_mergeSort, List.mem_mergeSort, List.mem_eraseDups]

/-- `SortedSet::from_vec v` is the set of `v`'s elements, `ofList v`, and satisfies the
    invariant. -/
theorem sortedSet_from_vec_spec (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (v : Slice K) :
    SortedSet.from_vec inst v ⦃ s =>
      sortedSet bk s = Std.ExtTreeSet.ofList (v.val.map bk) ∧ SetInv bk s ⦄ := by
  unfold SortedSet.from_vec
  step with sort_dedup_spec inst bk hkey v as ⟨r, hr, hA⟩
  refine ⟨?_, hA⟩
  apply Std.ExtTreeSet.ext_mem
  intro k
  rw [sortedSet, Std.ExtTreeSet.mem_ofList, Std.ExtTreeSet.mem_ofList, List.contains_iff_mem,
    List.contains_iff_mem, hr, List.mem_mergeSort, List.mem_eraseDups]

end Refines.JamCollections

namespace Refines.JamCollections
open jam_collections Bridge.JamCollections

/-! ## The hypothesis holds for each `Key` instance -/

/-- `u32` keys: Rust's comparison is `compare` on `Nat`. -/
theorem u32_keyRefines : KeyRefines U32.Insts.Jam_collectionsKey u32Nat := by
  intro a b
  simp only [U32.Insts.Jam_collectionsKey.key_cmp, u32Nat]
  rcases Nat.lt_trichotomy a.val b.val with h | h | h
  · have : a < b := h
    simp [this, Nat.compare_eq_lt.mpr h]
  · have : a = b := UScalar.eq_of_val_eq h
    subst this; simp
  · have h1 : ¬ a < b := by intro h'; have : a.val < b.val := h'; omega
    have h2 : a ≠ b := by intro h'; subst h'; omega
    simp [h1, h2, Nat.compare_eq_gt.mpr h]

/-- Comparing octet sequences by their first octets, then the rests. -/
theorem compare_cons (x y : UInt8) (xs ys : List UInt8) :
    compare (x :: xs) (y :: ys) = (compare x y).then (compare xs ys) := List.compare_cons_cons

theorem u8_compare (x y : Std.U8) :
    compare (UInt8.ofNat x.val) (UInt8.ofNat y.val) = compare x.val y.val := by
  have hx : x.val < 256 := by scalar_tac
  have hy : y.val < 256 := by scalar_tac
  have e1 : (UInt8.ofNat x.val).toNat = x.val := by simp [Nat.mod_eq_of_lt hx]
  have e2 : (UInt8.ofNat y.val).toNat = y.val := by simp [Nat.mod_eq_of_lt hy]
  simp only [compare, compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.ext_iff, e1, e2]

theorem octets32_length (a : Std.Array Std.U8 32#usize) : (octets32 a).length = 32 := by
  simp [octets32]

theorem octets32_drop (a : Std.Array Std.U8 32#usize) (i : Nat) (h : i < 32) :
    (octets32 a).drop i = UInt8.ofNat (a.val[i]'(by simpa using h)).val :: (octets32 a).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [octets32_length]; exact h)]
  simp [octets32]

/-- Loop of the `[u8; 32]` comparison: from index `i`, it compares the octets from `i` on. -/
theorem octets32_key_cmp_loop_spec (a b : Std.Array Std.U8 32#usize) (i : Usize)
    (hi : i.val ≤ 32) :
    ArrayU832.Insts.Jam_collectionsKey.key_cmp_loop a b i ⦃ o =>
      o = compare ((octets32 a).drop i.val) ((octets32 b).drop i.val) ⦄ := by
  unfold ArrayU832.Insts.Jam_collectionsKey.key_cmp_loop
  step*
  · have h : i.val < 32 := by scalar_tac
    have hl : i1.val < i2.val := by assumption
    rw [octets32_drop a _ h, octets32_drop b _ h, compare_cons, u8_compare, ← i1_post, ← i2_post,
      Nat.compare_eq_lt.mpr hl]
    rfl
  · have h : i.val < 32 := by scalar_tac
    have hne : i1 ≠ i2 := by simpa using ‹(i1 != i2) = true›
    have hne' : i1.val ≠ i2.val := fun e => hne (UScalar.eq_of_val_eq e)
    have hl : ¬ i1.val < i2.val := by assumption
    rw [octets32_drop a _ h, octets32_drop b _ h, compare_cons, u8_compare, ← i1_post, ← i2_post,
      Nat.compare_eq_gt.mpr (by omega)]
    rfl
  · have h : i.val < 32 := by scalar_tac
    have he : i1 = i2 := UScalar.eq_of_val_eq (by simpa using ‹¬(i1 != i2) = true›)
    rw [o_post, i3_post, octets32_drop a _ h, octets32_drop b _ h, compare_cons, u8_compare,
      ← i1_post, ← i2_post, he]
    simp
  · have h : i.val = 32 := by scalar_tac
    rw [h]
    simp [octets32]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

/-- `[u8; 32]` keys: Rust's comparison is `compare` on octet sequences (lexicographic). -/
theorem octets32_keyRefines : KeyRefines ArrayU832.Insts.Jam_collectionsKey octets32 := by
  intro a b
  have := octets32_key_cmp_loop_spec a b 0#usize (by simp)
  simpa [ArrayU832.Insts.Jam_collectionsKey, ArrayU832.Insts.Jam_collectionsKey.key_cmp] using this

end Refines.JamCollections

namespace Refines.JamCollections
open jam_collections Bridge.JamCollections Spec.Collections

/-! ## Witnesses: the hypotheses hold, and the theorems apply, at concrete instances -/

/-- Cloning a `Vec<u8>` never fails, so `CloneTotal` holds for byte-string values (storage and
    preimage values). -/
theorem cloneTotal_vec_u8 : CloneTotal (core.clone.CloneallocvecVec core.clone.CloneU8) := by
  intro x
  have h := Slice.clone_spec (clone := (core.clone.CloneU8).clone) (s := x.slice)
    (fun y _ => by simp [liftFun1])
  simp only [alloc.vec.CloneVec.clone]
  exact WP.spec_bind h (fun _ _ => by simp)

/-- Cloning a `u32` never fails. -/
theorem cloneTotal_u32 : CloneTotal core.clone.CloneU32 := by
  intro x; simp [liftFun1]

/-- A `Clone` instance that returns its argument (every `Clone` the accumulation context uses). -/
def CloneId {V : Type} (inst : core.clone.Clone V) : Prop := ∀ x, inst.clone x = ok x

theorem ok_of_spec_eq {α : Type} {m : Result α} {x : α} (h : m ⦃ r => x = r ⦄) : m = ok x := by
  cases m with
  | ret v => have := (WP.spec_ok (p := fun r => x = r) v).1 h; subst this; rfl
  | vis e k => exact ((WP.spec_vis (p := fun r => x = r) e k).1 h).elim
  | div => exact ((WP.spec_div (p := fun r => x = r)).1 h).elim

theorem cloneId_u8 : CloneId core.clone.CloneU8 := by intro x; simp [liftFun1]
theorem cloneId_u32 : CloneId core.clone.CloneU32 := by intro x; simp [liftFun1]
theorem cloneId_u64 : CloneId core.clone.CloneU64 := by intro x; simp [liftFun1]

theorem cloneId_vec {V : Type} {inst : core.clone.Clone V} (h : CloneId inst) :
    CloneId (core.clone.CloneallocvecVec inst) := by
  intro x
  have hs := Slice.clone_spec (clone := inst.clone) (s := x.slice) (fun y _ => h y)
  simp only [core.clone.CloneallocvecVec, alloc.vec.CloneVec.clone]
  rw [ok_of_spec_eq hs]; simp

theorem cloneId_array {V : Type} {n : Usize} {inst : core.clone.Clone V} (h : CloneId inst) :
    CloneId (core.clone.CloneArray n inst) := by
  intro x
  have hs := core.array.CloneArray.clone_spec inst x (fun y _ => h y)
  simp only [core.clone.CloneArray]
  exact ok_of_spec_eq hs

theorem cloneId_sortedMap {K V : Type} (inst : Key K) {vi : core.clone.Clone V} (h : CloneId vi) :
    CloneId (SortedMap.Insts.CoreCloneClone inst vi) := by
  intro m
  have he : CloneId (Entry.Insts.CoreCloneClone inst vi) := by
    intro e; simp only [Entry.Insts.CoreCloneClone, Entry.Insts.CoreCloneClone.clone, h e.value]
    cases e; simp
  simp only [SortedMap.Insts.CoreCloneClone, SortedMap.Insts.CoreCloneClone.clone]
  have := cloneId_vec he m
  simp only [core.clone.CloneallocvecVec] at this
  rw [this]; simp

theorem cloneId_sortedSet_u32 : CloneId (SortedSet.Insts.CoreCloneClone U32.Insts.Jam_collectionsKey) := by
  intro s
  simp only [SortedSet.Insts.CoreCloneClone, SortedSet.Insts.CoreCloneClone.clone]
  have := cloneId_vec cloneId_u32 s
  simp only [core.clone.CloneallocvecVec] at this
  show (do let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 s; ok v) = ok s
  rw [this]; simp

/-- `insert` on a map with `u32` keys (service ids) refines `ExtTreeMap.insert` on `Nat` keys. -/
theorem sortedMap_insert_u32 {V V' : Type} (bv : V → V') (m : SortedMap Std.U32 V) (k : Std.U32)
    (v : V) (h : MapInv u32Nat m) (hcap : m.val.length < Usize.max) :
    SortedMap.insert U32.Insts.Jam_collectionsKey m k v ⦃ m' =>
      sortedMap u32Nat bv m' = (sortedMap u32Nat bv m).insert k.val (bv v) ∧ MapInv u32Nat m' ⦄ :=
  sortedMap_insert_spec _ u32Nat bv u32_keyRefines m k v h hcap

/-- `get` on a map with 32-octet keys (hashes) refines `ExtTreeMap`'s lookup on octet sequences. -/
theorem sortedMap_get_octets32 {V V' : Type} (bv : V → V') (m : SortedMap (Std.Array Std.U8 32#usize) V)
    (k : Std.Array Std.U8 32#usize) (h : MapInv octets32 m) :
    SortedMap.get ArrayU832.Insts.Jam_collectionsKey m k ⦃ r =>
      r.map bv = (sortedMap octets32 bv m)[octets32 k]? ⦄ :=
  sortedMap_get_spec _ octets32 bv octets32_keyRefines m k h

/-- `remove` on a map from hashes to byte strings (as jam-lean's `entries`/`preimages`) refines
    `ExtTreeMap.erase`, with both hypotheses discharged. -/
theorem sortedMap_remove_octets32_bytes
    (m : SortedMap (Std.Array Std.U8 32#usize) (alloc.vec.Vec Std.U8))
    (k : Std.Array Std.U8 32#usize) (h : MapInv octets32 m) :
    SortedMap.remove ArrayU832.Insts.Jam_collectionsKey (core.clone.CloneallocvecVec core.clone.CloneU8)
      m k ⦃ r => r.1 = (sortedMap octets32 Bridge.bytes m).contains (octets32 k) ∧
        sortedMap octets32 Bridge.bytes r.2 = (sortedMap octets32 Bridge.bytes m).erase (octets32 k) ∧
        MapInv octets32 r.2 ⦄ :=
  sortedMap_remove_spec _ octets32 Bridge.bytes octets32_keyRefines _ cloneTotal_vec_u8 m k h

/-- `sort_dedup` on service ids is jam-lean's `l.eraseDups.mergeSort` (as in `JAM.Accumulation`). -/
theorem sort_dedup_u32 (v : Slice Std.U32) :
    sort_dedup U32.Insts.Jam_collectionsKey v ⦃ r =>
      r.val.map u32Nat = (v.val.map u32Nat).eraseDups.mergeSort leK ∧ Asc (r.val.map u32Nat) ⦄ :=
  sort_dedup_spec _ u32Nat u32_keyRefines v

/-- On `Nat`, the order `leK` used above is `List.mergeSort`'s default `≤`. -/
theorem leK_nat : (leK : Nat → Nat → Bool) = fun a b => decide (a ≤ b) := by
  funext a b
  unfold leK
  rcases Nat.lt_trichotomy a b with h | h | h
  · simp [Nat.compare_eq_lt.mpr h, Nat.le_of_lt h]
  · subst h; simp
  · simp [Nat.compare_eq_gt.mpr h, Nat.not_le.mpr h]

/-- `SortedSet::insert` on hashes refines `ExtTreeSet.insert` on octet sequences. -/
theorem sortedSet_insert_octets32 (s : SortedSet (Std.Array Std.U8 32#usize))
    (k : Std.Array Std.U8 32#usize) (h : SetInv octets32 s) (hcap : s.val.length < Usize.max) :
    SortedSet.insert ArrayU832.Insts.Jam_collectionsKey s k ⦃ s' =>
      sortedSet octets32 s' = (sortedSet octets32 s).insert (octets32 k) ∧ SetInv octets32 s' ⦄ :=
  sortedSet_insert_spec _ octets32 octets32_keyRefines s k h hcap

/-! ## Reachability: every map built through the API satisfies the invariant -/

/-- The maps the API builds: `empty`, a successful `from_sorted`, and `insert`/`remove` results. -/
inductive MapBuilt {K V : Type} (inst : Key K) (cv : core.clone.Clone V) : SortedMap K V → Prop
  | empty {m} : SortedMap.empty V inst = ok m → MapBuilt inst cv m
  | from_sorted {v m} : SortedMap.from_sorted inst v = ok (some m) → MapBuilt inst cv m
  | insert {m k v m'} : MapBuilt inst cv m → m.val.length < Usize.max →
      SortedMap.insert inst m k v = ok m' → MapBuilt inst cv m'
  | remove {m k r} : MapBuilt inst cv m → SortedMap.remove inst cv m k = ok r → MapBuilt inst cv r.2

variable {K V K' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
  [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]

/-- Every API-built map satisfies the invariant, so the `MapInv` hypotheses of the theorems above
    are discharged for every map a client can construct. -/
theorem mapBuilt_inv (inst : Key K) (cv : core.clone.Clone V) (hc : CloneTotal cv) (bk : K → K')
    (hkey : KeyRefines inst bk) {m : SortedMap K V} (hb : MapBuilt inst cv m) : MapInv bk m := by
  induction hb with
  | empty he =>
    have := sortedMap_empty_spec (V := V) (V' := Unit) inst bk (fun _ => ())
    rw [he, WP.spec_ok] at this; exact this.2
  | @from_sorted v _ he =>
    have := sortedMap_from_sorted_spec inst bk hkey v
    rw [he, WP.spec_ok] at this; exact (this.1 _ rfl).2
  | @insert m k v m' _ hcap he ih =>
    have := sortedMap_insert_spec (V' := Unit) inst bk (fun _ => ()) hkey m k v ih hcap
    rw [he, WP.spec_ok] at this; exact this.2
  | @remove m k r _ he ih =>
    have := sortedMap_remove_spec (V' := Unit) inst bk (fun _ => ()) hkey cv hc m k ih
    rw [he, WP.spec_ok] at this; exact this.2.2

/-- The sets the API builds: `empty`, a successful `from_sorted`, `from_vec`, and
    `insert`/`remove` results. -/
inductive SetBuilt {K : Type} (inst : Key K) : SortedSet K → Prop
  | empty {s} : SortedSet.empty inst = ok s → SetBuilt inst s
  | from_sorted {v s} : SortedSet.from_sorted inst v = ok (some s) → SetBuilt inst s
  | from_vec {v s} : SortedSet.from_vec inst v = ok s → SetBuilt inst s
  | insert {s k s'} : SetBuilt inst s → s.val.length < Usize.max →
      SortedSet.insert inst s k = ok s' → SetBuilt inst s'
  | remove {s k r} : SetBuilt inst s → SortedSet.remove inst s k = ok r → SetBuilt inst r.2

/-- Every API-built set satisfies the invariant. -/
theorem setBuilt_inv (inst : Key K) (bk : K → K') (hkey : KeyRefines inst bk) {s : SortedSet K}
    (hb : SetBuilt inst s) : SetInv bk s := by
  induction hb with
  | empty he =>
    have := sortedSet_empty_spec inst bk
    rw [he, WP.spec_ok] at this; exact this.2
  | @from_sorted v _ he =>
    have := sortedSet_from_sorted_spec inst bk hkey v
    rw [he, WP.spec_ok] at this; exact (this.1 _ rfl).2
  | @from_vec v _ he =>
    have := sortedSet_from_vec_spec inst bk hkey v
    rw [he, WP.spec_ok] at this; exact this.2
  | @insert s k s' _ hcap he ih =>
    have := sortedSet_insert_spec inst bk hkey s k ih hcap
    rw [he, WP.spec_ok] at this; exact this.2
  | @remove s k r _ he ih =>
    have := sortedSet_remove_spec inst bk hkey s k ih
    rw [he, WP.spec_ok] at this; exact this.2.2

end Refines.JamCollections
