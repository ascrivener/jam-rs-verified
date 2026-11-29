import Generated.JamPvm.Funs
import Bridge.JamPvm.Memory
import Spec.JamPvm.Memory

/-! # The Rust PVM memory refines jam-lean's (GP v0.8.1 §4.7, §A.4, §A.5)

Each theorem states that a function of `crates/jam-pvm/src/memory.rs`, as translated by Aeneas,
returns without panicking and computes jam-lean's value, with the Rust memory read as jam-lean's
through `Bridge.Pvm.memoryOf`. The proofs use jam-lean only through `Spec/JamPvm/Memory.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamPvm

open jam_pvm jam_pvm.memory Bridge.Pvm

/-! ## Sorted maps -/

section SortedMap

variable {V : Type}

/-- Strictly ascending keys: an earlier entry has a smaller key. -/
theorem key_lt_of_lt {l : List (U32 × V)} (hs : (l.map fun p => p.1.val).Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) : l[i].1.val < l[j].1.val := by
  rw [List.pairwise_iff_getElem] at hs
  have := hs i j (by simpa using hi) (by simpa using hj) hij
  simpa only [List.getElem_map] using this

theorem key_le_of_le {l : List (U32 × V)} (hs : (l.map fun p => p.1.val).Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) : l[i].1.val ≤ l[j].1.val := by
  rcases Nat.lt_or_eq_of_le hij with h | h
  · exact Nat.le_of_lt (key_lt_of_lt hs hi hj h)
  · subst h; exact Nat.le_refl _

/-- The binary search of `lower_bound`: with every entry before `lo` below `k` and every entry from
    `hi` on at least `k`, it returns the position `i` that splits the entries the same way. -/
theorem lower_bound_loop_spec (v : alloc.vec.Vec (U32 × V)) (k : U32) (lo hi : Usize)
    (hs : (v.val.map fun p => p.1.val).Pairwise (· < ·))
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ v.length)
    (hL : ∀ j (h : j < v.length), j < lo.val → v.val[j].1.val < k.val)
    (hR : ∀ j (h : j < v.length), hi.val ≤ j → k.val ≤ v.val[j].1.val) :
    memory.SortedMap.lower_bound_loop v k lo hi ⦃ i => i.val ≤ v.length ∧
      (∀ j (h : j < v.length), j < i.val → v.val[j].1.val < k.val) ∧
      (∀ j (h : j < v.length), i.val ≤ j → k.val ≤ v.val[j].1.val) ⦄ := by
  unfold memory.SortedMap.lower_bound_loop
  split
  · step*
    all_goals first
      | exact ⟨‹_›, ‹_›, ‹_›⟩
      | (intro j h hj
         have hm : mid.val < v.length := by scalar_tac
         have e : i2 = (v.val[mid.val]'hm).1 := by
           have := congrArg Prod.fst i2_post; simpa using this
         have := key_le_of_le hs h hm (by scalar_tac)
         rw [← e] at this
         scalar_tac)
      | (intro j h hj
         have hm : mid.val < v.length := by scalar_tac
         have e : i2 = (v.val[mid.val]'hm).1 := by
           have := congrArg Prod.fst i2_post; simpa using this
         have := key_le_of_le hs hm h (by scalar_tac)
         rw [← e] at this
         scalar_tac)
  · simp only [WP.spec_ok]
    refine ⟨by scalar_tac, hL, fun j h hj => hR j h (by scalar_tac)⟩
termination_by hi.val - lo.val
decreasing_by all_goals scalar_decr_tac

theorem lower_bound_spec (cp : core.marker.Copy V) (m : memory.SortedMap V) (k : U32)
    (hs : SortedInv m) :
    memory.SortedMap.lower_bound cp m k ⦃ i => i.val ≤ m.entries.length ∧
      (∀ j (h : j < m.entries.length), j < i.val → m.entries.val[j].1.val < k.val) ∧
      (∀ j (h : j < m.entries.length), i.val ≤ j → k.val ≤ m.entries.val[j].1.val) ⦄ := by
  unfold memory.SortedMap.lower_bound
  apply lower_bound_loop_spec _ _ _ _ hs (by scalar_tac) (by scalar_tac)
  · intro j _ h; scalar_tac
  · intro j h hj; scalar_tac

/-- The lookup of key `k` in the entries. -/
def lookup (l : List (U32 × V)) (j : Nat) : Option V := (l.find? fun p => p.1.val == j).map Prod.snd

/-- With every entry before `i` below `k` and every entry from `i` on at least `k`, `k` is present
    exactly when entry `i` has key `k`. -/
theorem lookup_of_split (l : List (U32 × V)) (k : U32) (i : Nat)
    (hs : (l.map fun p => p.1.val).Pairwise (· < ·))
    (hL : ∀ j (h : j < l.length), j < i → l[j].1.val < k.val)
    (hR : ∀ j (h : j < l.length), i ≤ j → k.val ≤ l[j].1.val) :
    lookup l k.val = if h : i < l.length then (if l[i].1.val = k.val then some l[i].2 else none)
      else none := by
  unfold lookup
  split
  · rename_i h
    split
    · rename_i hk
      have : l.find? (fun p => p.1.val == k.val) = some l[i] := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp [hk], i, h, rfl, fun j hj => ?_⟩
        have := hL j (by omega) hj
        simp; omega
      simp [this]
    · rename_i hk
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      simp only [beq_iff_eq]
      rcases Nat.lt_trichotomy j i with hji | rfl | hji
      · have := hL j hj hji; omega
      · exact hk
      · have h1 := key_lt_of_lt hs h hj hji
        have h2 := hR i h (Nat.le_refl _)
        omega
  · rename_i h
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have := hL j hj (by omega)
    simp only [beq_iff_eq]; omega

/-- `get k` is the lookup of `k`. -/
theorem get_spec (cp : core.marker.Copy V) (m : memory.SortedMap V) (k : U32) (hs : SortedInv m) :
    memory.SortedMap.get cp m k ⦃ r => r = lookup m.entries.val k.val ⦄ := by
  unfold memory.SortedMap.get
  step with lower_bound_spec cp m k hs as ⟨i, hi, hL, hR⟩
  rw [lookup_of_split m.entries.val k i.val hs hL hR]
  split
  · step*
    all_goals first
      | done
      | (have := congrArg Prod.fst i2_post; have h2 := congrArg Prod.snd i2_post
         simp_all)
      | (have := congrArg Prod.fst i2_post
         simp only at this
         rw [dif_pos (by scalar_tac)]
         split <;> simp_all)
  · simp only [WP.spec_ok]
    rw [dite_eq_right (by scalar_tac)]

theorem insertIdx_take_drop {α : Type} (l : List α) (i : Nat) (x : α) (h : i ≤ l.length) :
    l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction l generalizing i with
  | nil => simp at h; subst h; simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih i (by simp at h; omega)]

theorem lookup_append (A B : List (U32 × V)) (j : Nat) :
    lookup (A ++ B) j = (lookup A j).or (lookup B j) := by
  simp only [lookup, List.find?_append]
  cases A.find? (fun p => p.1.val == j) <;> simp

theorem lookup_eq_none_of {l : List (U32 × V)} {j : Nat} (h : ∀ p ∈ l, p.1.val ≠ j) :
    lookup l j = none := by
  simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]; exact h

/-- Putting entry `(k, v)` between `take i l` (keys below `k`) and `drop i' l` (keys above `k`), where
    the entries skipped between `i` and `i'` (at most one) have key `k`, keeps the keys strictly
    ascending and makes the lookup of `k` give `v`, every other lookup unchanged. -/
theorem insert_mid (l : List (U32 × V)) (i i' : Nat) (k : U32) (v : V)
    (hs : (l.map fun p => p.1.val).Pairwise (· < ·))
    (hii : i ≤ i') (hi1 : i' ≤ i + 1) (hlen : i' ≤ l.length)
    (hmid : ∀ (h : i < i'), (l[i]'(by omega)).1.val = k.val)
    (hL : ∀ j (h : j < l.length), j < i → l[j].1.val < k.val)
    (hR : ∀ j (h : j < l.length), i' ≤ j → k.val < l[j].1.val) :
    let l' := l.take i ++ (k, v) :: l.drop i'
    (l'.map fun p => p.1.val).Pairwise (· < ·) ∧
      ∀ j, lookup l' j = if j = k.val then some v else lookup l j := by
  intro l'
  have hA : ∀ p ∈ l.take i, p.1.val < k.val := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_take] at hj
    simpa [List.getElem_take] using hL j (by omega) (by omega)
  have hB : ∀ p ∈ l.drop i', k.val < p.1.val := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_drop] at hj
    simpa [List.getElem_drop] using hR (i' + j) (by omega) (by omega)
  refine ⟨?_, fun j => ?_⟩
  · have hsA : ((l.take i).map fun p => p.1.val).Pairwise (· < ·) := by
      rw [List.map_take]; exact hs.sublist (List.take_sublist _ _)
    have hsB : ((l.drop i').map fun p => p.1.val).Pairwise (· < ·) := by
      rw [List.map_drop]; exact hs.sublist (List.drop_sublist _ _)
    simp only [l', List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons,
      List.mem_map, List.mem_cons]
    refine ⟨hsA, ⟨fun b ⟨q, hq, hqb⟩ => hqb ▸ hB q hq, hsB⟩, ?_⟩
    rintro a ⟨p, hp, rfl⟩ b (rfl | ⟨q, hq, rfl⟩)
    · exact hA p hp
    · exact Nat.lt_trans (hA p hp) (hB q hq)
  · have hl : lookup l j = (lookup (l.take i) j).or (lookup (l.drop i) j) := by
      rw [← lookup_append, List.take_append_drop]
    have hAn : j = k.val → lookup (l.take i) j = none := fun hj =>
      lookup_eq_none_of (fun p hp => by have := hA p hp; omega)
    simp only [l', lookup_append]
    split
    · rename_i hj
      rw [hAn hj]
      simp [lookup, hj]
    · rename_i hj
      have hx : lookup ((k, v) :: l.drop i') j = lookup (l.drop i') j := by
        have : (k.val == j) = false := by simpa using Ne.symm hj
        simp only [lookup, List.find?_cons, this]
      rw [hx, hl]
      congr 1
      rcases Nat.eq_or_lt_of_le hii with h | h
      · rw [h]
      · have hi' : i' = i + 1 := by omega
        subst hi'
        have hil : i < l.length := by omega
        rw [List.drop_eq_getElem_cons hil]
        have : ((l[i]'hil).1.val == j) = false := by simpa [hmid h] using Ne.symm hj
        simp only [lookup, List.find?_cons, this]

/-- `insert k v` keeps the keys strictly ascending, and afterwards `k` maps to `v` and every other
    key as before. `hfit`: the map has fewer than `usize::MAX` entries (Aeneas's `Vec::insert` and
    `Vec::push` need it; it holds whenever `usize` has 64 bits, since the keys are distinct `u32`s). -/
theorem insert_spec (cp : core.marker.Copy V) (m : memory.SortedMap V) (k : U32) (v : V)
    (hs : SortedInv m) (hfit : m.entries.length < Usize.max) :
    memory.SortedMap.insert cp m k v ⦃ m' => SortedInv m' ∧
      ∀ j, lookup m'.entries.val j = if j = k.val then some v else lookup m.entries.val j ⦄ := by
  unfold memory.SortedMap.insert
  step with lower_bound_spec cp m k hs as ⟨i, hi, hL, hR⟩
  have finish : ∀ (l' : List (U32 × V)) (i' : Nat), i.val ≤ i' → i' ≤ i.val + 1 →
      i' ≤ m.entries.length →
      (∀ (h : i.val < m.entries.length), i.val < i' → (m.entries.val[i.val]'h).1.val = k.val) →
      (∀ j (h : j < m.entries.length), i' ≤ j → k.val < m.entries.val[j].1.val) →
      l' = m.entries.val.take i.val ++ (k, v) :: m.entries.val.drop i' →
      (l'.map fun p => p.1.val).Pairwise (· < ·) ∧
        ∀ j, lookup l' j = if j = k.val then some v else lookup m.entries.val j := by
    intro l' i' h1 h2 h3 hmid hR' e
    rw [e]
    exact insert_mid _ _ _ k v hs h1 h2 h3 (fun h => hmid (by omega) h) hL hR'
  split
  · step*
    all_goals first
      | (-- the key is present: overwrite it
         have e2 := congrArg Prod.fst i2_post
         have e3 := congrArg Prod.fst i3_post
         simp only at e2 e3
         have hk : (m.entries.val[i.val]'(by scalar_tac)).1 = k := by rw [← e2]; assumption
         have := finish (m.entries.val.set i.val (i3, v)) (i.val + 1) (by omega) (by omega)
           (by scalar_tac) (fun _ _ => by rw [hk])
           (fun j h hj => by
             have := key_lt_of_lt hs (i := i.val) (by scalar_tac) h (by omega)
             rw [hk] at this; exact this)
           (by rw [List.set_eq_take_append_cons_drop, if_pos (by scalar_tac), e3, hk])
         rw [index_mut_back_post]
         exact ⟨by unfold SortedInv; rw [alloc.vec.Vec.set_val_eq]; exact this.1,
           fun j => by rw [alloc.vec.Vec.set_val_eq]; exact this.2 j⟩)
      | (-- the key is absent and below some key: insert before position i
         have e2 := congrArg Prod.fst i2_post
         simp only at e2
         have hil : i.val < m.entries.length := by scalar_tac
         have hne : (m.entries.val[i.val]'hil).1.val ≠ k.val := by
           intro h
           have : i2 = k := by rw [e2]; exact UScalar.eq_of_val_eq h
           contradiction
         have := finish v1.val i.val (Nat.le_refl _) (by omega) (by omega)
           (fun _ h => absurd h (Nat.lt_irrefl _))
           (fun j h hj => by
             rcases Nat.eq_or_lt_of_le hj with rfl | hj'
             · have := hR i.val hil (Nat.le_refl _); omega
             · have h1 := key_lt_of_lt hs hil h hj'
               have := hR i.val hil (Nat.le_refl _); omega)
           (by rw [v1_post, insertIdx_take_drop _ _ _ (by omega)])
         exact ⟨this.1, this.2⟩)
  · step*
    have hil : i.val = m.entries.length := by scalar_tac
    have := finish v1.val i.val (Nat.le_refl _) (by omega) (by omega)
      (fun _ h => absurd h (Nat.lt_irrefl _))
      (fun j h hj => by omega)
      (by rw [v1_post, hil, List.take_length, List.drop_length])
    exact ⟨this.1, this.2⟩

end SortedMap

end Refines.JamPvm

namespace Refines.JamPvm

open jam_pvm jam_pvm.memory Bridge.Pvm

/-! ## The bridge, through lookups -/

theorem mapOf_getElem? {V β : Type} (f : V → β) (m : memory.SortedMap V) (hs : SortedInv m)
    (j : Nat) : (mapOf f m)[j]? = (lookup m.entries.val j).map f := by
  unfold mapOf
  rw [Spec.Pvm.getElem?_ofList_of_sorted _ (by rw [keys_entriesOf]; exact hs)]
  simp only [entriesOf, lookup, List.find?_map, Option.map_map]
  rfl

/-- After `insert`, the map is jam-lean's `insert`. -/
theorem mapOf_insert {V β : Type} (f : V → β) (m m' : memory.SortedMap V) (k : U32) (v : V)
    (hs : SortedInv m) (hs' : SortedInv m')
    (h : ∀ j, lookup m'.entries.val j = if j = k.val then some v else lookup m.entries.val j) :
    mapOf f m' = (mapOf f m).insert k.val (f v) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro j
  rw [mapOf_getElem? f m' hs', h, Std.ExtTreeMap.getElem?_insert, mapOf_getElem? f m hs]
  by_cases hj : j = k.val
  · subst hj; simp
  · rw [if_neg hj, if_neg (by rw [Nat.compare_eq_eq]; exact Ne.symm hj)]

/-- A sorted map has at most $2^{32}$ entries: its keys are distinct `u32`s. -/
theorem length_le_of_sorted {V : Type} (m : memory.SortedMap V) (hs : SortedInv m) :
    m.entries.length ≤ 2 ^ 32 := by
  have hnd : (m.entries.val.map fun p => p.1.val).Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have hsub : (m.entries.val.map fun p => p.1.val).toFinset ⊆ Finset.range (2 ^ 32) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    simp only [Finset.mem_range]; scalar_tac
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, List.length_map] at this
  simpa [alloc.vec.Vec.length] using this

/-- On a 64-bit target (`h64`), a sorted map is below Aeneas's vector size bound. -/
theorem fit_of_sorted {V : Type} (m : memory.SortedMap V) (hs : SortedInv m)
    (h64 : 2 ^ 32 < Usize.max) : m.entries.length < Usize.max :=
  Nat.lt_of_le_of_lt (length_le_of_sorted m hs) h64

theorem u32_mod (a : U32) : a.val % 2 ^ 32 = a.val := Nat.mod_eq_of_lt (by scalar_tac)

/-! ## Memory -/

theorem empty_spec : Memory.empty ⦃ m => MemInv m ∧ memoryOf m = PVM.Memory.empty ⦄ := by
  unfold Memory.empty memory.SortedMap.new
  step*
  refine ⟨⟨List.Pairwise.nil, List.Pairwise.nil⟩, ?_⟩
  rw [Spec.Pvm.empty_eq]
  simp [memoryOf, mapOf, entriesOf, Std.ExtTreeMap.ofList_nil]

/-- $\mu^\circlearrowleft_a$. -/
theorem read_spec (m : Memory) (a : U32) (hinv : MemInv m) :
    Memory.read m a ⦃ v => byte v = (memoryOf m).read a.val ⦄ := by
  unfold Memory.read
  step with get_spec _ m.bytes a hinv.1 as ⟨r, hr⟩
  rw [Spec.Pvm.read_eq, u32_mod, Std.ExtTreeMap.getD_eq_getD_getElem?]
  show _ ⦃ v => byte v = ((mapOf byte m.bytes)[a.val]?).getD 0 ⦄
  rw [mapOf_getElem? byte m.bytes hinv.1, ← hr]
  cases r <;> simp [byte]

/-- $\mu'^\circlearrowleft_a = v$, exactly (an explicit entry, as jam-lean's `write`). -/
theorem write_spec (m : Memory) (a : U32) (v : U8) (hinv : MemInv m)
    (h64 : 2 ^ 32 < Usize.max) :
    Memory.write m a v ⦃ m' => MemInv m' ∧ memoryOf m' = (memoryOf m).write a.val (byte v) ⦄ := by
  unfold Memory.write
  step with insert_spec _ m.bytes a v hinv.1 (fit_of_sorted _ hinv.1 h64) as ⟨b, hb, hl⟩
  refine ⟨⟨hb, hinv.2⟩, ?_⟩
  rw [Spec.Pvm.write_eq, u32_mod]
  simp only [memoryOf]
  rw [mapOf_insert byte m.bytes b a v hinv.1 hb hl]

theorem page_size_val : memory.PAGE_SIZE.val = 4096 := by
  simp [memory.PAGE_SIZE]

/-- $a \in \mathbb{V}_\mu$. -/
theorem readable_spec (m : Memory) (a : U32) (hinv : MemInv m) :
    Memory.readable m a ⦃ b => b = (memoryOf m).readable a.val ⦄ := by
  unfold Memory.readable
  step with U32.div_spec a (y := memory.PAGE_SIZE) (by simp [page_size_val]) as ⟨p, hp⟩
  step with get_spec _ m.pages p hinv.2 as ⟨r, hr⟩
  rw [Spec.Pvm.readable_eq]
  simp only [memoryOf]
  rw [mapOf_getElem? access m.pages hinv.2, show a.val / 4096 = p.val by rw [hp, page_size_val],
    ← hr]
  cases r <;> simp

/-- $a \in \mathbb{V}^\ast_\mu$. -/
theorem writable_spec (m : Memory) (a : U32) (hinv : MemInv m) :
    Memory.writable m a ⦃ b => b = (memoryOf m).writable a.val ⦄ := by
  unfold Memory.writable
  step with U32.div_spec a (y := memory.PAGE_SIZE) (by simp [page_size_val]) as ⟨p, hp⟩
  step with get_spec _ m.pages p hinv.2 as ⟨r, hr⟩
  rw [Spec.Pvm.writable_eq]
  simp only [memoryOf]
  rw [mapOf_getElem? access m.pages hinv.2, show a.val / 4096 = p.val by rw [hp, page_size_val],
    ← hr]
  rcases r with _ | (_ | _) <;> simp [access]

/-- Setting the access mode of page `p`: jam-lean's page map with `p` set. -/
theorem set_page_spec (m : Memory) (p : U32) (acc : memory.Access) (hinv : MemInv m)
    (h64 : 2 ^ 32 < Usize.max) :
    Memory.set_page m p acc ⦃ m' => MemInv m' ∧
      memoryOf m' = { memoryOf m with pages := (memoryOf m).pages.insert p.val (access acc) } ⦄ := by
  unfold Memory.set_page
  step with insert_spec _ m.pages p acc hinv.2 (fit_of_sorted _ hinv.2 h64) as ⟨q, hq, hl⟩
  refine ⟨⟨hinv.1, hq⟩, ?_⟩
  simp only [memoryOf]
  rw [mapOf_insert access m.pages q p acc hinv.2 hq hl]

/-! ## Multi-octet reads, loads and stores -/

/-- The address `a + k` (wrapping), as computed by the loops. -/
theorem addr_val (a : U32) (k : Usize) :
    (core.num.U32.wrapping_add a (UScalar.cast .U32 k)).val = (a.val + k.val) % 2 ^ 32 := by
  simp only [core.num.U32.wrapping_add_val_eq, UScalar.cast_val_eq, UScalarTy.numBits,
    UScalar.size]
  norm_num

theorem read_n_loop_spec (m : Memory) (a : U32) (n : Usize) (out : alloc.vec.Vec U8) (k : Usize)
    (hinv : MemInv m) (hk : k.val ≤ n.val) (hfit : out.length + (n.val - k.val) ≤ Usize.max) :
    Memory.read_n_loop m a n out k ⦃ out' => out'.val.map byte = out.val.map byte ++
      (List.range' k.val (n.val - k.val)).map fun j => (memoryOf m).read (a.val + j) ⦄ := by
  unfold Memory.read_n_loop
  split
  · step*
    step with read_spec m i1 hinv as ⟨i2, hi2⟩
    step with alloc.vec.Vec.push_spec out i2 (by scalar_tac) as ⟨out1, out1_post⟩
    step as ⟨k1, k1_post⟩
    step with read_n_loop_spec m a n out1 k1 hinv (by scalar_tac) (by scalar_tac) as ⟨r, hr⟩
    rw [hr, out1_post]
    have hrange : List.range' k.val (n.val - k.val) = k.val :: List.range' k1.val (n.val - k1.val) := by
      rw [show n.val - k.val = (n.val - k1.val) + 1 by scalar_tac, List.range'_succ, k1_post]
    have hrd : byte i2 = (memoryOf m).read (a.val + k.val) := by
      rw [hi2, i1_post, i_post, addr_val, ← Spec.Pvm.read_mod, Nat.mod_mod, Spec.Pvm.read_mod]
    simp [hrange, hrd]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-- $\mu^\circlearrowleft_{a \dots + n}$, appended to `out`. -/
theorem read_n_spec (m : Memory) (a : U32) (n : Usize) (out : alloc.vec.Vec U8) (hinv : MemInv m)
    (hfit : out.length + n.val ≤ Usize.max) :
    Memory.read_n m a n out ⦃ out' =>
      out'.val.map byte = out.val.map byte ++ (memoryOf m).readN a.val n.val ⦄ := by
  unfold Memory.read_n
  step with read_n_loop_spec m a n out 0#usize hinv (by simp) (by simpa using hfit) as ⟨r, hr⟩
  rw [hr, Spec.Pvm.readN_eq, List.range_eq_range']
  simp

theorem mul256_lt {x b P : Nat} (hx : x < P) (hb : b < 256) : x * 256 + b < P * 256 := by omega

theorem load_loop_spec (m : Memory) (a : U32) (x : U64) (k : Usize) (hinv : MemInv m)
    (hk : k.val ≤ 8) (hx : x.val < 256 ^ (8 - k.val)) :
    Memory.load_loop m a x k ⦃ r =>
      r.val = x.val * 256 ^ k.val + PVM.Num.decodeLE ((memoryOf m).readN a.val k.val) ⦄ := by
  unfold Memory.load_loop
  split
  · step as ⟨k1, hk1⟩
    have hpow : 256 ^ (8 - k.val) * 256 = 256 ^ (8 - k1.val) := by
      rw [← Nat.pow_succ]; congr 1; scalar_tac
    have hle : 256 ^ (8 - k1.val) ≤ 2 ^ 64 := by
      rw [show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : x.val * 256 < 256 ^ (8 - k1.val) := by rw [← hpow]; omega
    step as ⟨xi, hxi⟩
    step*
    step with read_spec m i2 hinv as ⟨b, hb⟩
    have hbv : b.val < 256 := by scalar_tac
    have hb' : b.val = ((memoryOf m).read (a.val + k1.val)).toNat := by
      rw [← byte_toNat, hb, i2_post, i1_post, addr_val, Spec.Pvm.read_mod]
    step as ⟨i4, hi4⟩
    step as ⟨x1, hx1⟩
    have hi4' : i4.val = b.val := by
      rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hx1' : x1.val = x.val * 256 + b.val := by rw [hx1, hxi, hi4']
    have hbound0 : x.val * 256 + b.val < 256 ^ (8 - k.val) * 256 := mul256_lt hx hbv
    have hbound : x.val * 256 + b.val < 256 ^ (8 - k1.val) :=
      calc x.val * 256 + b.val < 256 ^ (8 - k.val) * 256 := hbound0
        _ = 256 ^ (8 - k1.val) := hpow
    step with load_loop_spec m a x1 k1 hinv (by omega) (by rw [hx1']; exact hbound) as ⟨r, hr⟩
    rw [hr, hx1', show k.val = k1.val + 1 by omega, Spec.Pvm.readN_succ_right,
      Spec.Pvm.decodeLE_append_single, Spec.Pvm.length_readN, ← hb', Nat.pow_succ]
    ring
  · simp only [WP.spec_ok]
    have : k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.readN_zero, Spec.Pvm.decodeLE_nil]
termination_by k.val
decreasing_by scalar_decr_tac

/-- A load of `n ≤ 8` octets: $\mathcal{E}_n^{-1}(\mu^\circlearrowleft_{a \dots + n})$. -/
theorem load_spec (m : Memory) (a : U32) (n : Usize) (hinv : MemInv m) (hn : n.val ≤ 8) :
    Memory.load m a n ⦃ r => r.val = PVM.Num.decodeLE ((memoryOf m).readN a.val n.val) ⦄ := by
  unfold Memory.load
  step with load_loop_spec m a 0#u64 n hinv hn (by simp) as ⟨r, hr⟩
  simpa using hr

theorem store_loop_spec (m : Memory) (a : U32) (n k : Usize) (x : U64) (hinv : MemInv m)
    (hk : k.val ≤ n.val) (h64 : 2 ^ 32 < Usize.max) :
    Memory.store_loop m a n k x ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).writeN (a.val + k.val) (PVM.Num.encodeLE (n.val - k.val) x.val) ⦄ := by
  unfold Memory.store_loop
  split
  · step*
    step with write_spec m i1 i3 hinv h64 as ⟨m1, hm1, hw⟩
    step as ⟨x1, hx1⟩
    step as ⟨k1, hk1⟩
    step with store_loop_spec m1 a n k1 x1 hm1 (by scalar_tac) h64 as ⟨r, hr, hrw⟩
    refine ⟨hr, ?_⟩
    have hbyte : byte i3 = UInt8.ofNat (x.val % 256) := by
      simp only [byte, i3_post, UScalar.cast_val_eq, UScalarTy.numBits, i2_post]
      simp
    have ha : i1.val = (a.val + k.val) % 2 ^ 32 := by rw [i1_post, i_post, addr_val]
    rw [hrw, hw, hbyte, ha, Spec.Pvm.write_mod, hx1, hk1,
      show n.val - k.val = (n.val - (k.val + 1)) + 1 by scalar_tac, Spec.Pvm.encodeLE_succ,
      Spec.Pvm.writeN_cons, Nat.add_assoc]
  · simp only [WP.spec_ok]
    have : n.val - k.val = 0 := by scalar_tac
    simp [this, Spec.Pvm.encodeLE_zero, hinv]
termination_by n.val - k.val
decreasing_by scalar_decr_tac

/-- A store of the low `n` octets of `v`: $\mu'^\circlearrowleft_{a \dots + n} = \mathcal{E}_n(v)$, exactly.
    Any `n` (past 8 octets, $\mathcal{E}_n$ pads with zeros, as the Rust does). -/
theorem store_spec (m : Memory) (a : U32) (n : Usize) (v : U64) (hinv : MemInv m)
    (h64 : 2 ^ 32 < Usize.max) :
    Memory.store m a n v ⦃ m' => MemInv m' ∧
      memoryOf m' = (memoryOf m).writeN a.val (PVM.Num.encodeLE n.val v.val) ⦄ := by
  unfold Memory.store
  step with store_loop_spec m a n 0#usize v hinv (by simp) h64 as ⟨r, hr, hw⟩
  exact ⟨hr, by simpa using hw⟩

/-! ## The memory-access exception -/

/-- The exception for the first inaccessible offset, as `memoryException_range` gives it. -/
def firstException (μ : PVM.Memory) (w : Bool) (S n : Nat) : Option (Option Nat) :=
  match (List.range n).find? (fun j => !Spec.Pvm.accessible μ w ((S + j) % 2 ^ 32)) with
  | none => none
  | some j => Spec.Pvm.exceptionAt ((S + j) % 2 ^ 32)

theorem accessible_spec (m : Memory) (w : Bool) (a : U32) (hinv : MemInv m) :
    (if w then Memory.writable m a else Memory.readable m a) ⦃ b =>
      b = Spec.Pvm.accessible (memoryOf m) w a.val ⦄ := by
  cases w
  · simp only [Bool.false_eq_true, if_false, Spec.Pvm.accessible]; exact readable_spec m a hinv
  · simp only [if_true, Spec.Pvm.accessible]; exact writable_spec m a hinv

theorem find?_range_none {p : Nat → Bool} {n : Nat} (h : ∀ j, j < n → p j = false) :
    (List.range n).find? p = none := by
  rw [List.find?_eq_none]; intro x hx; simp only [List.mem_range] at hx; simp [h x hx]

theorem find?_range_some {p : Nat → Bool} {n k : Nat} (hk : k < n) (hp : p k = true)
    (h : ∀ j, j < k → p j = false) : (List.range n).find? p = some k := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hp, k, by simpa using hk, by simp, fun j hj => ?_⟩
  simp [h j hj]

theorem memory_exception_loop_spec (m : Memory) (start n : U64) (w : Bool) (k : U64)
    (hinv : MemInv m) (hk : k.val ≤ 2 ^ 32 + 4096)
    (hpre : ∀ j, j < k.val → j < n.val → Spec.Pvm.accessible (memoryOf m) w ((start.val + j) % 2 ^ 32)) :
    Memory.memory_exception_loop m start n w k ⦃ c =>
      memCheckOf c = firstException (memoryOf m) w start.val n.val ⦄ := by
  unfold Memory.memory_exception_loop
  split
  · step*
    · -- k < 2^32: test the address a = start + k
      have hi : i.val = 2 ^ 32 := by rw [i_post]; simp [U64.size, U64.numBits]
      have ha : a.val = (start.val + k.val) % 2 ^ 32 := by
        rw [a_post, UScalar.cast_val_eq, i1_post, core.num.U64.wrapping_add_val_eq]
        simp only [UScalarTy.numBits, UScalar.size, U64.size]
        omega
      step with accessible_spec m w a hinv as ⟨ok1, hok⟩
      have hpg : memory.PAGE_SIZE.val = 4096 := page_size_val
      split
      · -- accessible: skip to the next page
        step*
        intro j hj hjn
        by_cases hjk : j < k.val
        · exact hpre j hjk hjn
        · have hacc : Spec.Pvm.accessible (memoryOf m) w a.val = true := by rw [← hok]; assumption
          rw [← hacc]
          apply Spec.Pvm.accessible_of_page
          scalar_tac
      · -- inaccessible: k is the first inaccessible offset
        have hfind : (List.range n.val).find?
            (fun j => !Spec.Pvm.accessible (memoryOf m) w ((start.val + j) % 2 ^ 32)) = some k.val := by
          apply find?_range_some (by scalar_tac)
          · rw [← ha, ← hok]; simp_all
          · intro j hj; simpa using hpre j hj (by scalar_tac)
        unfold firstException
        rw [hfind]
        dsimp only
        rw [← ha]
        step*
        all_goals
          have h16 : i2.val = 65536 := by rw [i2_post]; simp [U32.size, U32.numBits]
          simp only [memCheckOf, Spec.Pvm.exceptionAt]
        · rw [if_pos (by scalar_tac)]
        · rw [if_neg (by scalar_tac)]
          have h5 : i5.val = a.val / 4096 * 4096 := by
            rw [i5_post, UScalar.cast_val_eq, i4_post, i3_post, hpg]
            exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
          rw [h5, Nat.mul_comm]
    · -- k ≥ 2^32: every address has been checked
      have hi : i.val = 2 ^ 32 := by rw [i_post]; simp [U64.size, U64.numBits]
      unfold firstException
      rw [find?_range_none]
      · rfl
      · intro j hj
        have := hpre (j % 2 ^ 32) (by scalar_tac) (by omega)
        rw [show (start.val + j % 2 ^ 32) % 2 ^ 32 = (start.val + j) % 2 ^ 32 by omega] at this
        simpa using this
  · -- k ≥ n: every offset has been checked
    simp only [WP.spec_ok]
    unfold firstException
    rw [find?_range_none]
    · rfl
    · intro j hj; simpa using hpre j (by scalar_tac) hj
termination_by 2 ^ 32 + 4096 - k.val
decreasing_by all_goals scalar_decr_tac

/-- $\varepsilon^\mu$ (GP eq. (A.9)) for the indices `A, …, A + n − 1`, all read (`w = false`) or all
    written (`w = true`), where `start` is `A mod 2^64`. `A` is jam-lean's raw index (a register plus an
    immediate, possibly beyond $2^{64}$); every instruction of jam-lean's `exec` reads or writes one such
    range and never both. -/
theorem memory_exception_spec (m : Memory) (start n : U64) (w : Bool) (A : Nat)
    (hA : start.val = A % 2 ^ 64) (hinv : MemInv m) :
    Memory.memory_exception m start n w ⦃ c => memCheckOf c =
      PVM.memoryException (memoryOf m) (if w then [] else PVM.Exec.indices A n.val)
        (if w then PVM.Exec.indices A n.val else []) ⦄ := by
  unfold Memory.memory_exception
  step with memory_exception_loop_spec m start n w 0#u64 hinv (by simp) (by simp) as ⟨c, hc⟩
  rw [hc, Spec.Pvm.memoryException_range]
  unfold firstException
  have hmod : ∀ j, (start.val + j) % 2 ^ 32 = (A + j) % 2 ^ 32 := by intro j; rw [hA]; omega
  simp only [hmod]
  rfl

end Refines.JamPvm
