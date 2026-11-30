import Generated.JamTrie.Funs
import Bridge.JamTrie
import Spec.JamTrie
import Spec.ByteArray
import Spec.Sets
import Refines.JamHash.Blake2b

/-! # The Rust state Merklization refines jam-lean's (GP v0.8.1 Appendix D)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamTrie.lean`.

Each theorem states that a function of `crates/jam-trie`, as translated by Aeneas, terminates
without panicking and returns exactly jam-lean's value. Functions taking a `Blake2b256` instance assume the shared
hypothesis `Bridge.HashRefines inst.hash256`: the instance computes Blake2b-256, the hash jam-lean's
trie definitions use. `leaf_model` applies `leaf_spec` to `Bridge.model` (jam-lean's own hash), so
the hypothesis is satisfiable and the theorem not vacuous.

Keys are `[u8; 31]` in Rust, so the theorems state jam-lean's definitions on 31-octet keys, the
paper's state keys $\mathbb{B}_{31}$ (GP §D.1); jam-lean's functions also accept other lengths. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamTrie

open jam_trie Bridge

/-- `src` written into `n` at offset `off`. -/
def copyInto {α : Type} (n : List α) (off : Nat) (src : List α) : List α :=
  n.take off ++ src ++ n.drop (off + src.length)

theorem copyInto_set {α : Type} (n : List α) (p : Nat) (x : α) (s : List α) (hp : p < n.length) :
    copyInto (n.set p x) (p + 1) s = copyInto n p (x :: s) := by
  simp only [copyInto, List.length_cons]
  rw [List.set_eq_take_append_cons_drop]; simp only [hp, ↓reduceIte]
  have h1 : (n.take p).length = p := by simp; omega
  simp [List.take_append, List.drop_append, h1, List.drop_drop, Nat.add_comm, Nat.add_left_comm]

theorem copyInto_nil {α : Type} (n : List α) (off : Nat) :
    copyInto n off [] = n := by simp [copyInto]

/-- The first copy loop of `branch`: octets `i..32` of `l` into the same positions of `n`. -/
@[step] theorem branch_loop0_spec (l : Array U8 32#usize) (n : Array U8 64#usize) (i : Usize)
    (hi : i.val ≤ 32) :
    branch_loop0 l n i ⦃ n' => n'.val = copyInto n.val i.val (l.val.drop i.val) ⦄ := by
  unfold branch_loop0
  split
  · step*
    have hl : i.val < l.val.length := by scalar_tac
    rw [n'_post, i2_post, a_post, Array.set_val_eq, i1_post,
      copyInto_set _ _ _ _ (by scalar_tac), ← List.drop_eq_getElem_cons hl]
  · have : i.val = 32 := by scalar_tac
    simp [this, copyInto_nil]
termination_by 32 - i.val
decreasing_by scalar_decr_tac


/-- The second copy loop of `branch`: octets `j..32` of `r` into positions `32 + j..64` of `n`. -/
@[step] theorem branch_loop1_spec (r : Array U8 32#usize) (n : Array U8 64#usize) (j : Usize)
    (hj : j.val ≤ 32) :
    branch_loop1 r n j ⦃ n' => n'.val = copyInto n.val (32 + j.val) (r.val.drop j.val) ⦄ := by
  unfold branch_loop1
  split
  · step*
    have hl : j.val < r.val.length := by scalar_tac
    rw [n'_post, j1_post, a_post, Array.set_val_eq, i1_post, i_post, ← Nat.add_assoc,
      copyInto_set _ _ _ _ (by scalar_tac), ← List.drop_eq_getElem_cons hl]
  · have : j.val = 32 := by scalar_tac
    simp [this, copyInto_nil]
termination_by 32 - j.val
decreasing_by scalar_decr_tac

theorem ofNat_and_127 (b : U8) : UInt8.ofNat (b &&& 127#u8).val = UInt8.ofNat b.val &&& 0x7f := by
  have hb := b.hBounds
  apply UInt8.toNat_inj.mp
  simp only [UScalar.val_and, UInt8.toNat_and, UInt8.toNat_ofNat]
  simp [Nat.and_two_pow_sub_one_eq_mod (n := 7)] at *
  omega

/-- $B(l, r)$: the Rust `branch l r` returns exactly `JAM.Trie.branch l r`. -/
theorem branch_spec (l r : Array U8 32#usize) :
    branch l r ⦃ n => octets n.val = JAM.Trie.branch (octets l.val) (octets r.val) ⦄ := by
  unfold branch
  step*
  have hl := l.property
  obtain ⟨b, lt, hb⟩ : ∃ b lt, l.val = b :: lt := by
    match h : l.val with
    | b :: lt => exact ⟨b, lt, rfl⟩
    | [] => simp [h] at hl
  have hib : i = b := by simp only [i_post, hb, List.getElem_cons_zero]
  rw [hb] at hl
  subst hib

  have hr := r.property
  have hi1 : UInt8.ofNat i1.val = UInt8.ofNat i.val &&& 0x7f := by rw [i1_post, ofNat_and_127]
  rw [n_post, n1_post, a_post, hb]
  have hlt : lt.length = 31 := by simp at hl; omega
  simp [Spec.Trie.branch_cons, copyInto, Array.set_val_eq, Array.repeat_val, hlt, hr, hi1, octets]


/-- The key loop of `leaf`: octets `i..31` of `k` into positions `1 + i..32` of `n`. -/
@[step] theorem leaf_loop0_spec (k : Array U8 31#usize) (n : Array U8 64#usize) (i : Usize)
    (hi : i.val ≤ 31) :
    leaf_loop0 k n i ⦃ n' => n'.val = copyInto n.val (1 + i.val) (k.val.drop i.val) ⦄ := by
  unfold leaf_loop0
  split
  · step*
    have hl : i.val < k.val.length := by scalar_tac
    rw [n'_post, i3_post, a_post, Array.set_val_eq, i1_post, i2_post, ← Nat.add_assoc,
      copyInto_set _ _ _ _ (by scalar_tac), ← List.drop_eq_getElem_cons hl]
  · have : i.val = 31 := by scalar_tac
    simp [this, copyInto_nil]
termination_by 31 - i.val
decreasing_by scalar_decr_tac

/-- The embedded-value loop of `leaf`: octets `j..` of `v` into positions `32 + j..` of `n`. -/
@[step] theorem leaf_loop1_spec (v : Slice U8) (n : Array U8 64#usize) (j : Usize)
    (hv : v.length ≤ 32) (hj : j.val ≤ v.length) :
    leaf_loop1 v n j ⦃ n' => n'.val = copyInto n.val (32 + j.val) (v.val.drop j.val) ⦄ := by
  unfold leaf_loop1
  simp only [Slice.len]
  split
  · step*
    have hl : j.val < v.val.length := by scalar_tac
    rw [n'_post, j1_post, a_post, Array.set_val_eq, i1_post, i2_post, ← Nat.add_assoc,
      copyInto_set _ _ _ _ (by scalar_tac), ← List.drop_eq_getElem_cons hl]
  · have : j.val = v.length := by scalar_tac
    simp [this, copyInto_nil]
termination_by v.length - j.val
decreasing_by scalar_decr_tac

/-- The hashed-value loop of `leaf`: octets `j..32` of `d` into positions `32 + j..64` of `n`. -/
@[step] theorem leaf_loop2_spec (n : Array U8 64#usize) (d : Array U8 32#usize) (j : Usize)
    (hj : j.val ≤ 32) :
    leaf_loop2 n d j ⦃ n' => n'.val = copyInto n.val (32 + j.val) (d.val.drop j.val) ⦄ := by
  unfold leaf_loop2
  split
  · step*
    have hl : j.val < d.val.length := by scalar_tac
    rw [n'_post, j1_post, a_post, Array.set_val_eq, i_post, i1_post, ← Nat.add_assoc,
      copyInto_set _ _ _ _ (by scalar_tac), ← List.drop_eq_getElem_cons hl]
  · have : j.val = 32 := by scalar_tac
    simp [this, copyInto_nil]
termination_by 32 - j.val
decreasing_by scalar_decr_tac

/-- $L(k, v)$: given a `Blake2b256` instance computing Blake2b-256, the Rust `leaf k v` returns exactly
    `JAM.Trie.leaf k v`, for every 31-octet key `k` and value `v`. -/
theorem leaf_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (k : Array U8 31#usize) (v : Slice U8) :
    leaf inst k v ⦃ n => octets n.val = JAM.Trie.leaf (octets k.val) (octets v.val) ⦄ := by
  obtain ⟨d, hd, hdo0⟩ := hH v
  have hdo : octets d.val = (JAM.Blake2b.hash256 ⟨(octets v.val).toArray⟩).toList := by
    rw [octets_eq_byteArr, hdo0, Spec.toList_eq_data]; rfl
  have hk := k.property
  have hds := d.property
  unfold leaf
  step*
  · -- |v| ≤ 32
    have hvl : v.val.length ≤ 32 := by scalar_tac
    have hi3 : UInt8.ofNat i3.val = UInt8.ofNat (0x80 + (octets v.val).length) := by
      rw [i3_post, i2_post]; simp [UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [Spec.Trie.leaf_of_le _ _ (by simpa using hvl), n_post, a_post,
      Array.set_val_eq, n1_post]
    simp [copyInto, Array.repeat_val, hk, octets] at hi3 ⊢
    refine ⟨hi3, ?_⟩
    rw [List.drop_append, show ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0] : List UInt8) = List.replicate 32 0 from rfl]
    simp [hk]
    exact List.drop_replicate (n := 32) (a := (0 : UInt8)) (i := v.val.length)
  · have hgt : 32 < (octets v.val).length := by simp; scalar_tac
    simp only [hd]
    step*
    rw [Spec.Trie.leaf_of_gt _ _ hgt, ← hdo, n_post, a_post, Array.set_val_eq, n1_post]
    simp [copyInto, Array.repeat_val, hk, hds, octets]

/-- Bit `i` of a key: the Rust `bit k i` returns exactly `JAM.Trie.bit k i`, for every 31-octet
    key `k` and index `i` (0 past bit 247). -/
theorem bit_spec (k : Array U8 31#usize) (i : Usize) :
    bit k i ⦃ b => b = JAM.Trie.bit (octets k.val) i.val ⦄ := by
  have hk := k.property
  unfold bit
  step*
  · have ho : i.val / 8 < (octets k.val).length := by simp; scalar_tac
    rw [Spec.Trie.bit_of_lt _ _ ho]
    have h1 : (octets k.val)[i.val / 8].toNat = i1.val := by
      have := i1.hBounds
      simp only [octets, List.getElem_map, i1_post, o_post]
      simp at this ⊢
    have h7 : 7 - i.val % 8 = i3.val := by scalar_tac
    have h5 : i5.val = (i1.val >>> i3.val) % 2 := by
      rw [i5_post, UScalar.val_and, i4_post, ← Nat.and_one_is_mod]; rfl
    rw [h1, h7, Nat.testBit, Nat.one_and_eq_mod_two]
    have : i5 = 1#u8 ↔ i5.val = 1 := by
      constructor
      · intro h; simp [h]
      · intro h; apply UScalar.eq_of_val_eq; simpa using h
    simp only [this, h5]
    rcases Nat.mod_two_eq_zero_or_one (i1.val >>> i3.val) with h | h <;> simp [h]
  · rw [Spec.Trie.bit_of_ge _ _ (by simp; scalar_tac)]

/-! ## $M$ -/

/-- A `HashRefines` hash returns, as octets, jam-lean's Blake2b-256 of its input's octets. -/
theorem hash_octets {f : Slice U8 → Result (Array U8 32#usize)} (hH : HashRefines f)
    (s : Slice U8) :
    ∃ r, f s = ok r ∧ octets r.val = (JAM.Blake2b.hash256 ⟨(octets s.val).toArray⟩).toList := by
  obtain ⟨r, hr, hro⟩ := hH s
  refine ⟨r, hr, ?_⟩
  rw [octets_eq_byteArr, hro, Spec.toList_eq_data]; rfl

/-- A dictionary entry as the Rust holds it: a 31-octet key and a value. -/
abbrev Entry := Array U8 31#usize × alloc.vec.Vec U8

/-- An entry as jam-lean's `(key, value)` pair of octet lists. -/
def entry (e : Entry) : List UInt8 × List UInt8 := (octets e.1.val, octets e.2.val)

/-- `entry` is injective (it is `octets` on each component). -/
theorem entry_injective : Function.Injective entry := by
  rintro ⟨k₁, v₁⟩ ⟨k₂, v₂⟩ h
  simp only [entry, Prod.mk.injEq] at h
  have hk := octets_injective h.1
  have hv := octets_injective h.2
  rw [Prod.mk.injEq]
  refine ⟨(Array.eq_iff _ _).mpr hk, ?_⟩
  cases v₁; cases v₂
  congr 1
  exact (Slice.eq_iff _ _).mpr hv

/-- The entries `d[j]` for `j` in `idx`, as jam-lean's list of pairs. -/
def entries (d : Slice Entry) (idx : List Usize) : List (List UInt8 × List UInt8) :=
  idx.map fun j => entry d.val[j.val]!

/-- The predicate `select` keeps: bit `depth` of the key of `d[j]` is `b`. -/
def selects (d : Slice Entry) (depth : Nat) (b : Bool) (j : Usize) : Bool :=
  JAM.Trie.bit (octets d.val[j.val]!.1.val) depth == b

@[step] theorem select_loop_spec (d : Slice Entry) (idx : Slice Usize) (depth : Usize) (b : Bool)
    (out : alloc.vec.Vec Usize) (i : Usize)
    (hidx : ∀ j ∈ idx.val, j.val < d.length) (hi : i.val ≤ idx.length)
    (hout : out.length ≤ i.val) :
    select_loop d idx depth b out i ⦃ out' =>
      out'.val = out.val ++ (idx.val.drop i.val).filter (selects d depth.val b) ⦄ := by
  unfold select_loop
  simp only [Slice.len]
  split
  · have hlt : i.val < idx.length := by scalar_tac
    have hj := hidx (idx.val[i.val]'hlt) (List.getElem_mem _)
    step
    step
    have hk : k = (d.val[j.val]!).1 := by
      rw [getElem!_pos d.val j.val (by scalar_tac), ← k_post]
    step with bit_spec
    have hsel : selects d depth.val b j = decide (x = b) := by
      simp only [selects, x_post, hk]
      cases JAM.Trie.bit _ _ <;> cases b <;> rfl
    have hdrop : idx.val.drop i.val = j :: idx.val.drop (i.val + 1) := by
      rw [j_post]; exact List.drop_eq_getElem_cons _
    split
    · rename_i hxb
      step*
      case hout =>
        simp only [alloc.vec.Vec.length, out1_post, List.length_append, List.length_singleton]
        scalar_tac
      rw [out'_post, out1_post, i2_post, hdrop, List.filter_cons, hsel]
      simp [hxb]
    · rename_i hxb
      step*
      rw [out'_post, i2_post, hdrop, List.filter_cons, hsel]
      simp [hxb]
  · have : i.val = idx.length := by scalar_tac
    simp [this]
termination_by idx.length - i.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl; scalar_tac)

@[step] theorem select_spec (d : Slice Entry) (idx : Slice Usize) (depth : Usize) (b : Bool)
    (hidx : ∀ j ∈ idx.val, j.val < d.length) :
    select d idx depth b ⦃ out => out.val = idx.val.filter (selects d depth.val b) ⦄ := by
  unfold select
  step*
  simp [out_post]

theorem entries_filter (d : Slice Entry) (idx : List Usize) (depth : Nat) (b : Bool) :
    entries d (idx.filter (selects d depth b)) =
      (entries d idx).filter (fun e => JAM.Trie.bit e.1 depth == b) := by
  simp only [entries, List.filter_map, entry, Function.comp_def]
  rfl

/-- $M$: given a `Blake2b256` instance refining Blake2b-256 (`HashRefines`), the Rust `merkle fuel depth d idx` returns
    exactly `JAM.Trie.merkle fuel depth` of the entries `d[j]`, `j ∈ idx`. The hypotheses: the
    indices are in bounds, and `depth + fuel` fits a `usize`. -/
theorem merkle_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256) (d : Slice Entry) :
    ∀ (n : Nat) (fuel depth : Usize) (idx : Slice Usize), fuel.val = n →
      (∀ j ∈ idx.val, j.val < d.length) → depth.val + fuel.val ≤ Usize.max →
      merkle inst fuel depth d idx ⦃ r =>
        octets r.val = JAM.Trie.merkle fuel.val depth.val (entries d idx.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro fuel depth idx hf hidx hb
    unfold merkle
    step
    split
    · have he : idx.val = [] := by simp_all
      simp [he, entries, Spec.Trie.merkle_nil, Spec.Trie.zeroHash_eq, octets]
    simp only [Slice.len]
    split
    · rename_i hne h1
      have hl1 : idx.val.length = 1 := by scalar_tac
      obtain ⟨j, hj⟩ : ∃ j, idx.val = [j] := List.length_eq_one_iff.mp hl1
      have hjd : j.val < d.length := hidx j (by simp [hj])
      step
      step
      step with leaf_spec inst hH
      obtain ⟨r, hr, hro⟩ := hash_octets hH (Array.to_slice n)
      simp [lift, hr]
      have hij : i1 = j := by simp only [hj, List.getElem_cons_zero] at i1_post; exact i1_post
      subst hij
      have hdj : d.val[i1.val]! = (a, v) := by
        rw [getElem!_pos d.val i1.val hjd, ← a_post]
      have hent : entries d idx.val = [(octets a.val, octets v.val)] := by
        simp only [entries, hj, List.map_cons, List.map_nil, hdj, entry]
      rw [hro, hent, Spec.Trie.merkle_single, Spec.Trie.hashNode_eq]
      simp only [Array.val_to_slice] at *
      rw [n_post]
      have hv : (v.deref).val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hv]
    rename_i hne h1
    have hl2 : 2 ≤ (entries d idx.val).length := by
      have : idx.val.length ≠ 1 := by
        intro hc; apply h1; apply UScalar.eq_of_val_eq; simp [hc]
      simp only [entries, List.length_map]
      have : idx.val ≠ [] := by
        intro hc; simp [hc] at b_post; exact hne b_post
      have := List.length_pos_iff.mpr this
      omega
    split
    · rw [hf, Spec.Trie.merkle_zero _ _ hl2]
      simp [Spec.Trie.zeroHash_eq, octets]
    · rename_i hf0; exfalso; apply hf0; apply UScalar.eq_of_val_eq; simp [hf]
  | succ m ih =>
    intro fuel depth idx hf hidx hb
    unfold merkle
    step
    split
    · have he : idx.val = [] := by simp_all
      simp [he, entries, Spec.Trie.merkle_nil, Spec.Trie.zeroHash_eq, octets]
    simp only [Slice.len]
    split
    · rename_i hne h1
      have hl1 : idx.val.length = 1 := by scalar_tac
      obtain ⟨j, hj⟩ : ∃ j, idx.val = [j] := List.length_eq_one_iff.mp hl1
      have hjd : j.val < d.length := hidx j (by simp [hj])
      step
      step
      step with leaf_spec inst hH
      obtain ⟨r, hr, hro⟩ := hash_octets hH (Array.to_slice n)
      simp [lift, hr]
      have hij : i1 = j := by simp only [hj, List.getElem_cons_zero] at i1_post; exact i1_post
      subst hij
      have hdj : d.val[i1.val]! = (a, v) := by
        rw [getElem!_pos d.val i1.val hjd, ← a_post]
      have hent : entries d idx.val = [(octets a.val, octets v.val)] := by
        simp only [entries, hj, List.map_cons, List.map_nil, hdj, entry]
      rw [hro, hent, Spec.Trie.merkle_single, Spec.Trie.hashNode_eq]
      simp only [Array.val_to_slice] at *
      rw [n_post]
      have hv : (v.deref).val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [hv]
    rename_i hne h1
    have hl2 : 2 ≤ (entries d idx.val).length := by
      have : idx.val.length ≠ 1 := by
        intro hc; apply h1; apply UScalar.eq_of_val_eq; simp [hc]
      simp only [entries, List.length_map]
      have : idx.val ≠ [] := by
        intro hc; simp [hc] at b_post; exact hne b_post
      have := List.length_pos_iff.mpr this
      omega
    split
    · rename_i hf0; simp [hf0] at hf
    rename_i hf0
    have hderef : ∀ w : alloc.vec.Vec Usize, w.deref.val = w.val := by
      intro w; simp [alloc.vec.Vec.deref, Slice.from_val]
    step
    step
    step
    step
    have hl_in : ∀ j ∈ l.deref.val, j.val < d.length := by
      intro j hj; rw [hderef, l_post] at hj; exact hidx j (List.mem_of_mem_filter hj)
    have hr_in : ∀ j ∈ r.deref.val, j.val < d.length := by
      intro j hj; rw [hderef, r_post] at hj; exact hidx j (List.mem_of_mem_filter hj)
    step with ih i1 i2 l.deref (by scalar_tac) hl_in (by scalar_tac)
    step with ih i1 i2 r.deref (by scalar_tac) hr_in (by scalar_tac)
    step with branch_spec
    obtain ⟨res, hres, hro⟩ := hash_octets hH (Array.to_slice n)
    simp [lift, hres]
    have hfn : fuel.val = m + 1 := hf
    have hi1 : i1.val = m := by scalar_tac
    rw [hro, hfn, Spec.Trie.merkle_succ _ _ _ hl2, Spec.Trie.hashNode_eq]
    simp only [Array.val_to_slice]
    rw [n_post, ml_post, mr_post, hderef, hderef, l_post, r_post, entries_filter, entries_filter,
      hi1, i2_post]
    simp

/-- The loop of `root`: appends the indices `i..|d|`. -/
@[step] theorem root_loop_spec (d : Slice Entry) (idx : alloc.vec.Vec Usize) (i : Usize)
    (hin : ∀ j ∈ idx.val, j.val < d.length) (hi : i.val ≤ d.length) (hlen : idx.length ≤ i.val) :
    root_loop d idx i ⦃ idx' => (∀ j ∈ idx'.val, j.val < d.length) ∧
      entries d idx'.val = entries d idx.val ++ (d.val.drop i.val).map entry ⦄ := by
  unfold root_loop
  simp only [Slice.len]
  split
  · have hlt : i.val < d.length := by scalar_tac
    step*
    case hin =>
      intro j hj
      simp [idx1_post] at hj
      rcases hj with hj | hj
      · exact hin j hj
      · subst hj; exact hlt
    case hlen =>
      simp only [alloc.vec.Vec.length, idx1_post, List.length_append, List.length_singleton]
      scalar_tac
    refine ⟨idx'_post, ?_⟩
    have hm : (d.val.map entry).drop i.val =
        entry d.val[i.val] :: (d.val.map entry).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp
    rw [idx'_post1, idx1_post, i2_post]
    simp [entries, List.getElem?_eq_getElem hlt, hm]
  · have : i.val = d.length := by scalar_tac
    simp_all
termination_by d.length - i.val
decreasing_by have : (1#usize).val = 1 := rfl; scalar_tac

/-- $M(d)$: given a `Blake2b256` instance refining Blake2b-256 (`HashRefines`), the Rust `root d` returns exactly
    `JAM.Trie.merkle 248 0` of the entries of `d`, in order. -/
theorem root_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256) (d : Slice Entry) :
    root inst d ⦃ r => octets r.val = JAM.Trie.merkle 248 0 (d.val.map entry) ⦄ := by
  unfold root
  step*
  case hin => simp
  have hderef : idx.deref.val = idx.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  step with merkle_spec inst hH d 248 248#usize 0#usize idx.deref rfl
    (by rw [hderef]; exact idx_post) (by scalar_tac)
  rw [r_post, hderef, idx_post1]
  simp [entries]


/-! ## Key order and `SortedEntries` -/

/-- `compare` of two octets is `compare` of their values. -/
theorem cmp_u8 (x y : U8) : compare (UInt8.ofNat x.val) (UInt8.ofNat y.val) = compare x.val y.val := by
  have hx := x.hBounds; have hy := y.hBounds
  simp at hx hy
  have ex : (UInt8.ofNat x.val).toNat = x.val := by simp
  have ey : (UInt8.ofNat y.val).toNat = y.val := by simp
  rw [← ex, ← ey]
  generalize UInt8.ofNat x.val = a
  generalize UInt8.ofNat y.val = b
  simp only [compare, compareOfLessAndEq, UInt8.lt_iff_toNat_lt, UInt8.ext_iff]
  simp [UInt8.ofNat_toNat]

/-- The loop of `key_lt`: from position `i`, whether the rest of `a` is before the rest of `b`. -/
@[step] theorem key_lt_loop_spec (a b : Array U8 31#usize) (i : Usize) (hi : i.val ≤ 31) :
    key_lt_loop a b i ⦃ r =>
      r = decide (compare (octets (a.val.drop i.val)) (octets (b.val.drop i.val)) = .lt) ⦄ := by
  have ha := a.property; have hb := b.property
  unfold key_lt_loop
  split
  · have hlt : i.val < 31 := by scalar_tac
    have hia : i.val < a.val.length := by simp [ha]; omega
    have hib : i.val < b.val.length := by simp [hb]; omega
    have hda : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hia
    have hdb : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hib
    step
    step
    rw [hda, hdb, octets_cons, octets_cons, Spec.Trie.compare_cons_cons, ← i1_post, ← i2_post,
      cmp_u8]
    split
    · rename_i hne
      have hne' : i1.val ≠ i2.val := by
        intro h; apply (bne_iff_ne.mp hne); exact UScalar.eq_of_val_eq h
      have hlt : (i1 < i2) ↔ i1.val < i2.val := Iff.rfl
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · simp [Nat.compare_eq_lt.mpr h, hlt, h]
      · simp [Nat.compare_eq_gt.mpr h, hlt, Nat.not_lt.mpr (Nat.le_of_lt h)]
    · rename_i heq
      have he : i1.val = i2.val := by simpa using heq
      step*
  · have : i.val = 31 := by scalar_tac
    simp [this, ha, hb]
termination_by 31 - i.val
decreasing_by have : (1#usize).val = 1 := rfl; scalar_tac

/-- `key_lt a b`: whether key `a` is before key `b` in the map's key order (`compare`). -/
@[step] theorem key_lt_spec (a b : Array U8 31#usize) :
    key_lt a b ⦃ r => r = decide (compare (octets a.val) (octets b.val) = .lt) ⦄ := by
  unfold key_lt
  step*
  simpa using r_post

/-- The key of entry `j` of `v`, as octets. -/
def keyAt (v : Slice Entry) (j : Nat) : List UInt8 := octets v.val[j]!.1.val

/-- The loop of `keys_strictly_ascending`: from position `i`, whether each key is before the next. -/
@[step] theorem keys_strictly_ascending_loop_spec (v : Slice Entry) (i : Usize) (hi : 1 ≤ i.val) :
    keys_strictly_ascending_loop v i ⦃ r => r = decide (∀ j, i.val ≤ j → j < v.length →
      compare (keyAt v (j - 1)) (keyAt v j) = .lt) ⦄ := by
  unfold keys_strictly_ascending_loop
  simp only [Slice.len]
  split
  · have hlt : i.val < v.length := by scalar_tac
    step
    step
    step
    step
    have hka : octets a.val = keyAt v (i.val - 1) := by
      rw [keyAt, getElem!_pos v.val (i.val - 1) (by scalar_tac)]
      simp only [← i2_post, ← a_post]
    have hka1 : octets a1.val = keyAt v i.val := by
      rw [keyAt, getElem!_pos v.val i.val hlt]
      simp only [← a1_post]
    rw [hka, hka1] at b_post
    split
    · rename_i hb
      step*
      rw [r_post, i3_post]
      apply decide_eq_decide.mpr
      constructor
      · intro h j hj hjl
        rcases Nat.eq_or_lt_of_le hj with e | e
        · subst e; simpa [‹b = true›] using b_post.symm
        · exact h j (by omega) hjl
      · intro h j hj hjl; exact h j (by omega) hjl
    · rename_i hb
      simp only [WP.spec_ok]
      have : ¬ compare (keyAt v (i.val - 1)) (keyAt v i.val) = .lt := by simpa [hb] using b_post.symm
      refine (decide_eq_false ?_).symm
      intro h; exact this (h i.val (Nat.le_refl _) hlt)
  · have : v.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine (decide_eq_true ?_).symm
    intro j hj hjl; omega
termination_by v.length - i.val
decreasing_by have : (1#usize).val = 1 := rfl; scalar_tac

/-- A list is pairwise related by a transitive `r` iff each element is related to the next. -/
theorem pairwise_iff_adjacent {β : Type} {r : β → β → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) (l : List β) :
    l.Pairwise r ↔ ∀ j (h1 : 1 ≤ j) (h : j < l.length), r l[j - 1] l[j] := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h j h1 hj; exact h (j - 1) j (by omega) hj (by omega)
  · intro h i j hi hj hij
    induction j with
    | zero => omega
    | succ k ih =>
      have hk := h (k + 1) (by omega) hj
      simp only [Nat.add_sub_cancel] at hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e | e
      · subst e; exact hk
      · exact htrans _ _ _ (ih (by omega) e) hk

/-- The invariant of `SortedEntries`: keys strictly ascending in the map's key order. -/
def KeysAscending (l : List Entry) : Prop :=
  (l.map entry).Pairwise (fun a b => compare a.1 b.1 = .lt)

theorem keysAscending_iff (v : Slice Entry) :
    KeysAscending v.val ↔ ∀ j, 1 ≤ j → j < v.length →
      compare (keyAt v (j - 1)) (keyAt v j) = .lt := by
  have htr : ∀ a b c : List UInt8 × List UInt8, compare a.1 b.1 = .lt → compare b.1 c.1 = .lt →
      compare a.1 c.1 = .lt := fun a b c h1 h2 => Std.TransCmp.lt_trans h1 h2
  rw [KeysAscending, pairwise_iff_adjacent htr]
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro h j h1 hj
    have hj' : j < v.val.length := hj
    have := h j h1 hj'
    rw [keyAt, keyAt, getElem!_pos v.val _ (by omega), getElem!_pos v.val _ hj']
    exact this
  · intro h j h1 hj
    have := h j h1 hj
    rw [keyAt, keyAt, getElem!_pos v.val _ (by omega), getElem!_pos v.val _ hj] at this
    exact this

/-- `keys_strictly_ascending v` decides `KeysAscending v`. -/
@[step] theorem keys_strictly_ascending_spec (v : Slice Entry) :
    keys_strictly_ascending v ⦃ r => (r = true ↔ KeysAscending v.val) ⦄ := by
  unfold keys_strictly_ascending
  step*
  rw [r_post, keysAscending_iff, decide_eq_true_iff]

/-- The constructor of `SortedEntries` (its type invariant): `from_sorted v` returns the entries
    unchanged when their keys are strictly ascending, and `None` exactly when they are not. -/
theorem from_sorted_spec (v : alloc.vec.Vec Entry) :
    SortedEntries.from_sorted v ⦃ o => (o = some v ∧ KeysAscending v.val) ∨
      (o = none ∧ ¬ KeysAscending v.val) ⦄ := by
  have hderef : v.deref.val = v.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
  unfold SortedEntries.from_sorted
  step*

/-- The hash hypothesis of `leaf_spec` is satisfiable: with `Bridge.model` (jam-lean's own
    $\mathcal{H}$) as the `Blake2b256` instance, the theorem applies. -/
theorem leaf_model (k : Array U8 31#usize) (v : Slice U8) :
    leaf (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit) k v ⦃ n =>
      octets n.val = JAM.Trie.leaf (octets k.val) (octets v.val) ⦄ :=
  leaf_spec ⟨Bridge.model⟩ Bridge.hashRefines_model k v

/-- $M(d)$ of a dictionary: given a `Blake2b256` instance refining Blake2b-256 and entries in strictly
    ascending key order, the Rust `root d` returns exactly `JAM.Trie.root` of the dictionary they
    list. -/
theorem root_dict_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : Slice Entry) (hs : KeysAscending d.val) :
    root inst d ⦃ r => octets r.val = JAM.Trie.root (Std.ExtTreeMap.ofList (d.val.map entry)) ⦄ := by
  have := root_spec inst hH d
  rwa [Spec.Trie.root_eq, Spec.toList_ofList_of_sorted_keys _ hs]

/-- `root_sorted` of a dictionary built by `SortedEntries::from_sorted v` is `JAM.Trie.root` of
    the dictionary `v` lists: the order hypothesis of `root_dict_spec` is discharged by the
    constructor (`from_sorted_spec`). -/
theorem root_sorted_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (v : alloc.vec.Vec Entry) (s : SortedEntries) (h : SortedEntries.from_sorted v = ok (some s)) :
    root_sorted inst s ⦃ r =>
      octets r.val = JAM.Trie.root (Std.ExtTreeMap.ofList (v.val.map entry)) ⦄ := by
  have hspec := from_sorted_spec v
  rw [h, WP.spec_ok] at hspec
  rcases hspec with ⟨hsv, hs⟩ | ⟨hn, _⟩
  · cases hsv
    have hderef : (alloc.vec.Vec.deref v).val = v.val := by
      simp [alloc.vec.Vec.deref, Slice.from_val]
    unfold root_sorted
    have := root_dict_spec inst hH (alloc.vec.Vec.deref v) (by rw [hderef]; exact hs)
    rw [hderef] at this
    exact this
  · cases hn

/-- The hash hypothesis of `root_spec` is satisfiable: with `Bridge.model` (jam-lean's own
    $\mathcal{H}$) as the `Blake2b256` instance, the theorem applies. -/
theorem root_model (d : Slice Entry) :
    root (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit) d ⦃ r =>
      octets r.val = JAM.Trie.merkle 248 0 (d.val.map entry) ⦄ :=
  root_spec ⟨Bridge.model⟩ Bridge.hashRefines_model d

/-- Likewise for `root_sorted_spec`. -/
theorem root_sorted_model (v : alloc.vec.Vec Entry) (s : SortedEntries)
    (h : SortedEntries.from_sorted v = ok (some s)) :
    root_sorted (⟨Bridge.model⟩ : jam_hash.Blake2b256 Unit) s ⦃ r =>
      octets r.val = JAM.Trie.root (Std.ExtTreeMap.ofList (v.val.map entry)) ⦄ :=
  root_sorted_spec ⟨Bridge.model⟩ Bridge.hashRefines_model v s h

/-! ## With the proved Blake2b-256: no hash hypothesis

`jam_hash::Blake2b` satisfies `HashRefines` by theorem (`Refines.JamHash.Blake2b.blake2b_hashRefines`),
so each theorem above holds for it with no hash hypothesis. -/

/-- $L(k, v)$ with the proved Blake2b-256. -/
theorem leaf_blake2b (k : Array U8 31#usize) (v : Slice U8) :
    leaf jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 k v ⦃ n =>
      octets n.val = JAM.Trie.leaf (octets k.val) (octets v.val) ⦄ :=
  leaf_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines k v

/-- $M$ (with fuel 248, as `JAM.Trie.root`) with the proved Blake2b-256. -/
theorem root_blake2b (d : Slice Entry) :
    root jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 d ⦃ r =>
      octets r.val = JAM.Trie.merkle 248 0 (d.val.map entry) ⦄ :=
  root_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines d

/-- $M(d)$ of a dictionary in strictly ascending key order, with the proved Blake2b-256. -/
theorem root_dict_blake2b (d : Slice Entry) (hs : KeysAscending d.val) :
    root jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 d ⦃ r =>
      octets r.val = JAM.Trie.root (Std.ExtTreeMap.ofList (d.val.map entry)) ⦄ :=
  root_dict_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines d hs

/-- `root_sorted` with the proved Blake2b-256: no hash and no order hypothesis. -/
theorem root_sorted_blake2b (v : alloc.vec.Vec Entry) (s : SortedEntries)
    (h : SortedEntries.from_sorted v = ok (some s)) :
    root_sorted jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 s ⦃ r =>
      octets r.val = JAM.Trie.root (Std.ExtTreeMap.ofList (v.val.map entry)) ⦄ :=
  root_sorted_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines v s h

end Refines.JamTrie
