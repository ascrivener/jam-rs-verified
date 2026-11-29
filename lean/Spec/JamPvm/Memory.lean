import PVM.Exec
import Mathlib.Tactic.Ring

/-! # Characterisation of jam-lean's PVM memory (GP v0.8.1 §4.7, §A.4)

The refinement proofs of `Refines/JamPvm/Memory.lean` use jam-lean's `PVM.Memory`, `PVM.Num.decodeLE`,
`PVM.Num.encodeLE` and `PVM.memoryException` only through these lemmas. The first section is about
Std's `ExtTreeMap` alone: a map built from a list with strictly ascending keys. -/

namespace Spec.Pvm

open PVM

/-! ## Maps built from strictly ascending lists (Std only) -/

section SortedMap

variable {β : Type}

/-- Strictly ascending keys are pairwise distinct for `compare`. -/
theorem distinct_of_sorted {l : List (Nat × β)} (h : (l.map Prod.fst).Pairwise (· < ·)) :
    l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
  rw [List.pairwise_map] at h
  exact h.imp (fun {a b} hab heq => by rw [Nat.compare_eq_eq] at heq; omega)

/-- A lookup in a map built from a list with strictly ascending keys is a lookup in the list. -/
theorem getElem?_ofList_of_sorted (l : List (Nat × β)) (h : (l.map Prod.fst).Pairwise (· < ·))
    (j : Nat) : (Std.ExtTreeMap.ofList l compare)[j]? = (l.find? (fun p => p.1 == j)).map Prod.snd := by
  have hd := distinct_of_sorted h
  cases hf : l.find? (fun p => p.1 == j) with
  | none =>
    rw [Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false]
    · rfl
    · simp only [List.find?_eq_none, beq_iff_eq] at hf
      simpa using fun v hv => hf ⟨j, v⟩ hv rfl
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hk : p.1 = j := by simpa using List.find?_some hf
    rw [Std.ExtTreeMap.getElem?_ofList_of_mem (k := p.1) (by simp [hk]) hd hmem]
    rfl

/-- `getD` in a map built from a list with strictly ascending keys. -/
theorem getD_ofList_of_sorted (l : List (Nat × β)) (h : (l.map Prod.fst).Pairwise (· < ·))
    (j : Nat) (d : β) :
    (Std.ExtTreeMap.ofList l compare).getD j d = ((l.find? (fun p => p.1 == j)).map Prod.snd).getD d := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, getElem?_ofList_of_sorted l h]

/-- A map built from a list with strictly ascending keys lists exactly that list. -/
theorem toList_ofList_of_sorted (l : List (Nat × β)) (h : (l.map Prod.fst).Pairwise (· < ·)) :
    (Std.ExtTreeMap.ofList l compare).toList = l := by
  have hord := (Std.ExtTreeMap.ofList l compare).ordered_keys_toList
  have hl : l.Pairwise (fun a b => compare a.1 b.1 = .lt) := by
    rw [List.pairwise_map] at h
    exact h.imp (fun {a b} hab => by rw [Nat.compare_eq_lt]; exact hab)
  have hnd : ∀ l' : List (Nat × β), l'.Pairwise (fun a b => compare a.1 b.1 = .lt) → l'.Nodup := by
    intro l' hl'
    exact hl'.imp (fun {a b} hab heq => by subst heq; simp at hab)
  have hperm : (Std.ExtTreeMap.ofList l compare).toList.Perm l := by
    rw [List.perm_ext_iff_of_nodup (hnd _ hord) (hnd _ hl)]
    rintro ⟨k, v⟩
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, getElem?_ofList_of_sorted l h]
    constructor
    · intro hget
      obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp hget
      have hk : p.1 = k := by simpa using List.find?_some hp
      have := List.mem_of_find?_eq_some hp
      rwa [show p = (k, v) from Prod.ext hk hpv] at this
    · intro hmem
      cases hf : l.find? (fun p => p.1 == k) with
      | none =>
        simp only [List.find?_eq_none, beq_iff_eq] at hf
        exact absurd rfl (hf _ hmem)
      | some p =>
        have hk : p.1 = k := by simpa using List.find?_some hf
        have hpm := List.mem_of_find?_eq_some hf
        have hpv : p.2 = v := by
          have hd := distinct_of_sorted h
          have h1 := Std.ExtTreeMap.getElem?_ofList_of_mem (k := k) (k' := k) (by simp) hd hmem
          have h2 := Std.ExtTreeMap.getElem?_ofList_of_mem (k := p.1) (k' := k) (by simp [hk]) hd hpm
          rw [h1] at h2; exact (Option.some.inj h2).symm
        simp [hpv]
  refine hperm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hord hl
  rw [Std.OrientedCmp.eq_swap (cmp := compare), hba] at hab
  simp at hab

end SortedMap

/-! ## jam-lean's memory -/

theorem two32_eq : two32 = 2 ^ 32 := rfl

theorem empty_eq : Memory.empty = { bytes := ∅, pages := ∅ } := rfl

theorem read_eq (μ : Memory) (i : Nat) : μ.read i = μ.bytes.getD (i % 2 ^ 32) 0 := rfl

theorem write_eq (μ : Memory) (i : Nat) (v : UInt8) :
    μ.write i v = { μ with bytes := μ.bytes.insert (i % 2 ^ 32) v } := rfl

theorem readable_eq (μ : Memory) (i : Nat) :
    μ.readable i = (μ.pages[i / 4096]?).isSome := rfl

theorem writable_eq (μ : Memory) (i : Nat) :
    μ.writable i = (μ.pages[i / 4096]? == some .write) := rfl

theorem readN_eq (μ : Memory) (a n : Nat) :
    μ.readN a n = (List.range n).map fun k => μ.read (a + k) := rfl

theorem readN_zero (μ : Memory) (a : Nat) : μ.readN a 0 = [] := rfl

theorem readN_succ (μ : Memory) (a n : Nat) : μ.readN a (n + 1) = μ.read a :: μ.readN (a + 1) n := by
  simp only [Memory.readN, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; omega

theorem writeN_nil (μ : Memory) (a : Nat) : μ.writeN a [] = μ := rfl

theorem writeN_cons (μ : Memory) (a : Nat) (b : UInt8) (bs : List UInt8) :
    μ.writeN a (b :: bs) = (μ.write a b).writeN (a + 1) bs := rfl

theorem readN_succ_right (μ : Memory) (a n : Nat) :
    μ.readN a (n + 1) = μ.readN a n ++ [μ.read (a + n)] := by
  simp [Memory.readN, List.range_succ]

theorem length_readN (μ : Memory) (a n : Nat) : (μ.readN a n).length = n := by
  simp [Memory.readN]

theorem write_mod (μ : Memory) (i : Nat) (v : UInt8) : μ.write (i % 2 ^ 32) v = μ.write i v := by
  simp [write_eq]

theorem decodeLE_append_single (l : List UInt8) (b : UInt8) :
    Num.decodeLE (l ++ [b]) = Num.decodeLE l + 256 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [Num.decodeLE]
  | cons c l ih => simp [Num.decodeLE, ih, Nat.pow_succ]; ring

theorem read_mod (μ : Memory) (i : Nat) : μ.read (i % 2 ^ 32) = μ.read i := by
  simp [read_eq]

theorem decodeLE_nil : Num.decodeLE [] = 0 := rfl

theorem decodeLE_cons (b : UInt8) (bs : List UInt8) :
    Num.decodeLE (b :: bs) = b.toNat + 256 * Num.decodeLE bs := rfl

theorem encodeLE_zero (x : Nat) : Num.encodeLE 0 x = [] := rfl

theorem encodeLE_succ (n x : Nat) :
    Num.encodeLE (n + 1) x = UInt8.ofNat (x % 256) :: Num.encodeLE n (x / 256) := rfl

/-! ## The memory-access exception for one range -/

/-- Whether address `a` is accessible for a read (`w = false`) or a write (`w = true`). -/
def accessible (μ : Memory) (w : Bool) (a : Nat) : Bool := if w then μ.writable a else μ.readable a

/-- $\varepsilon^\mu$ as jam-lean computes it from the first inaccessible offset. -/
def exceptionAt (a : Nat) : Option (Option Nat) :=
  if a < 2 ^ 16 then some none else some (some (4096 * (a / 4096)))

theorem min?_eq_head?_of_sorted (l : List Nat) (h : l.Pairwise (· < ·)) : l.min? = l.head? := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [List.head?_cons, List.min?_eq_some_iff']
    refine ⟨List.mem_cons_self, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (List.rel_of_pairwise_cons h hb)

/-- $\varepsilon^\mu$ (GP eq. (A.9)) for indices `A, …, A + n − 1` that are all read or all written:
    given by the first offset whose address is inaccessible. -/
theorem memoryException_range (μ : Memory) (A n : Nat) (w : Bool) :
    memoryException μ (if w then [] else Exec.indices A n) (if w then Exec.indices A n else []) =
      match (List.range n).find? (fun k => !accessible μ w ((A + k) % 2 ^ 32)) with
      | none => none
      | some k => exceptionAt ((A + k) % 2 ^ 32) := by
  have hsorted : (Exec.indices A n).Pairwise (· < ·) := by
    unfold Exec.indices
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp (fun h => by omega)
  have key : ∀ q : Nat → Bool, ((Exec.indices A n).filter q).min? =
      ((List.range n).find? (fun k => q (A + k))).map (A + ·) := by
    intro q
    rw [min?_eq_head?_of_sorted _ (hsorted.sublist List.filter_sublist), List.head?_filter]
    unfold Exec.indices
    rw [List.find?_map]
    rfl
  unfold memoryException
  cases w with
  | false =>
    have hx : (Exec.indices A n).filter (fun i => !μ.readable (i % two32)) =
        (Exec.indices A n).filter (fun i => !accessible μ false (i % 2 ^ 32)) := rfl
    simp only [Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]
    rw [hx, key]
    cases (List.range n).find? (fun k => !accessible μ false ((A + k) % 2 ^ 32)) <;>
      simp [exceptionAt, two32, pageSize]
  | true =>
    have hx : (Exec.indices A n).filter (fun i => !μ.writable (i % two32)) =
        (Exec.indices A n).filter (fun i => !accessible μ true (i % 2 ^ 32)) := rfl
    simp only [if_true, List.filter_nil, List.nil_append]
    rw [hx, key]
    cases (List.range n).find? (fun k => !accessible μ true ((A + k) % 2 ^ 32)) <;>
      simp [exceptionAt, two32, pageSize]

/-- Accessibility is decided page by page. -/
theorem accessible_of_page (μ : Memory) (w : Bool) {a b : Nat} (h : a / 4096 = b / 4096) :
    accessible μ w a = accessible μ w b := by
  cases w <;> simp [accessible, readable_eq, writable_eq, h]

/-- Setting the mode of one page inserts it into the page map, or erases it for $\emptyset$. -/
theorem setPages_one (μ : Memory) (p : Nat) (acc : Option Access) :
    μ.setPages p 1 acc =
      { μ with pages := match acc with
        | some a => μ.pages.insert p a
        | none => μ.pages.erase p } := by
  cases acc <;> simp [Memory.setPages]

/-- One more page: setting `n + 1` pages from `first` is setting `n`, then page `first + n` alone. -/
theorem setPages_succ_one (μ : Memory) (first n : Nat) (acc : Option Access) :
    μ.setPages first (n + 1) acc = (μ.setPages first n acc).setPages (first + n) 1 acc := by
  cases acc <;> simp [Memory.setPages, List.range_succ, List.foldl_append]

end Spec.Pvm
