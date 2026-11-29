import Generated.JamTrie.Funs
import Bridge.JamTrie
import Spec.JamTrie
import Spec.ByteArray

/-! # The Rust state Merklization refines jam-lean's (GP v0.8.1 Appendix D)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamTrie.lean`.

Each theorem states that a function of `crates/jam-trie`, as translated by Aeneas, terminates
without panicking and returns exactly jam-lean's value. Functions taking a `Hasher` assume the shared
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

/-- $L(k, v)$: given a `Hasher` computing Blake2b-256, the Rust `leaf k v` returns exactly
    `JAM.Trie.leaf k v`, for every 31-octet key `k` and value `v`. -/
theorem leaf_spec {T : Type} (inst : Hasher T) (hH : HashRefines inst.hash256)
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

/-- The hash hypothesis of `leaf_spec` is satisfiable: with `Bridge.model` (jam-lean's own
    $\mathcal{H}$) as the `Hasher`, the theorem applies. -/
theorem leaf_model (k : Array U8 31#usize) (v : Slice U8) :
    leaf (⟨Bridge.model⟩ : Hasher Unit) k v ⦃ n =>
      octets n.val = JAM.Trie.leaf (octets k.val) (octets v.val) ⦄ :=
  leaf_spec ⟨Bridge.model⟩ Bridge.hashRefines_model k v

end Refines.JamTrie
