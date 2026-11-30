import Generated.JamAccumulate.Funs
import Refines.JamCodec
import Bridge.JamAccumulation
import Spec.JamAccumulate.Accumulation

/-! # The ready queue refines jam-lean's (GP v0.8.1 §12.1)

`crates/jam-accumulate/src/queue.rs` against jam-lean's `editQueue`, `pkgs`, `deps` and
`readyOrder`. Hash sets are strictly ascending vectors (`Bridge.hashSet`, the `ofList` exception of
the bridge rules, with the order invariant); set equalities are proved through membership
(`Std.ExtTreeSet.ext_contains`). -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Queue

open jam_accumulate Bridge

/-- A hash, as Aeneas translates `[u8; 32]`. -/
abbrev H32 := Std.Array U8 32#usize

/-- Strictly ascending in jam-lean's order on octet sequences. -/
def Asc (l : List (Std.Array U8 32#usize)) : Prop :=
  (l.map hashList).Pairwise (fun a b => compare a b = .lt)

/-! ## Comparisons -/

theorem hash_lt_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32) :
    queue.hash_lt_loop a b i ⦃ r =>
      (r = true ↔ compare ((hashList a).drop i.val) ((hashList b).drop i.val) = .lt) ⦄ := by
  unfold queue.hash_lt_loop
  split
  · have hi32 : i.val < 32 := by scalar_tac
    have hdrop : ∀ h : Std.Array U8 32#usize, (hashList h).drop i.val =
        UInt8.ofNat (h.val[i.val]'(by scalar_tac)).val :: (hashList h).drop (i.val + 1) := by
      intro h
      rw [List.drop_eq_getElem_cons (by simp; omega), Refines.JamCodec.hashList_getElem]
    step*
    · have hne : i1 ≠ i2 := by simpa using ‹(i1 != i2) = true›
      have hne' : UInt8.ofNat i1.val ≠ UInt8.ofNat i2.val := by
        intro h; apply hne
        have := (Bridge.map_ofNat_inj [i1] [i2]).mp (by simpa using h)
        simpa using this
      rw [hdrop a, hdrop b, ← i1_post, ← i2_post, Spec.compare_cons_ne _ _ _ _ hne']
      have h1 : (UInt8.ofNat i1.val).toNat = i1.val := by simp
      have h2 : (UInt8.ofNat i2.val).toNat = i2.val := by simp
      rw [h1, h2]; simp [UScalar.lt_equiv]
    · have heq : i1 = i2 := by
        by_contra h; exact ‹¬(i1 != i2) = true› (by simp [bne_iff_ne, h])
      rw [‹r = true ↔ _›, hdrop a, hdrop b, ← i1_post, ← i2_post, heq, Spec.compare_cons_eq,
        i3_post]
  · have : i.val = 32 := by scalar_tac
    simp [this]
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem hash_lt_spec (a b : Std.Array U8 32#usize) :
    queue.hash_lt a b ⦃ r => (r = true ↔ compare (hashList a) (hashList b) = .lt) ⦄ := by
  have := hash_lt_loop_spec a b 0#usize (by simp)
  simpa using this

theorem hash_eq_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32) :
    queue.hash_eq_loop a b i ⦃ r =>
      (r = true ↔ ∀ j (hj : j < 32), i.val ≤ j → a.val[j]'(by scalar_tac) = b.val[j]'(by scalar_tac)) ⦄ := by
  unfold queue.hash_eq_loop
  split
  · step*
  · simp only [WP.spec_ok, true_iff]; intro j hj hij; scalar_tac
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step]
theorem hash_eq_spec (a b : Std.Array U8 32#usize) : queue.hash_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold queue.hash_eq
  apply WP.spec_mono (hash_eq_loop_spec a b 0#usize (by simp))
  intro r hr
  rw [hr]
  constructor
  · intro h
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j h1 h2
    exact h j (by simpa using h1) (Nat.zero_le _)
  · rintro rfl j hj _; rfl

/-- `contains s k`: $k \in s$. -/
theorem contains_loop_spec (s : Slice H32) (k : H32) (i : Usize)
    (hi : i.val ≤ s.length) :
    queue.contains_loop s k i ⦃ r => (r = true ↔ k ∈ s.val.drop i.val) ⦄ := by
  unfold queue.contains_loop
  simp only []
  split
  · step*
    · have hlt : i.val < s.val.length := by scalar_tac
      have hm : s.val[i.val] ∈ s.val.drop i.val := by
        rw [List.drop_eq_getElem_cons hlt]; exact List.mem_cons_self
      simpa [← b_post.mp ‹_›, a_post] using hm
    · rw [‹r = true ↔ _›]
      have hlt : i.val < s.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt, i2_post]
      have hne : ¬ s.val[i.val] = k := fun e => ‹¬ b = true› (b_post.mpr (a_post.trans e))
      simp only [List.mem_cons]
      constructor
      · intro hm; exact Or.inr (by simpa using hm)
      · rintro (e | hm)
        · exact absurd e.symm hne
        · simpa using hm
  · simp only [WP.spec_ok, false_iff]
    have : s.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem contains_spec (s : Slice H32) (k : H32) :
    queue.contains s k ⦃ r => (r = true ↔ k ∈ s.val) ⦄ := by
  unfold queue.contains
  simpa using contains_loop_spec s k 0#usize (by scalar_tac)

end Refines.JamAccumulate.Queue
