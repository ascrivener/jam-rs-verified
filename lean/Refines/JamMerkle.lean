import Generated.JamMerkle.Funs
import Bridge.Hash
import Bridge.JamTrie
import Spec.JamMerkle
import Spec.ByteArray

/-! # The Rust binary Merkle trees refine jam-lean's (GP v0.8.1 Appendix E)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamMerkle.lean`.

Each theorem states that a function of `crates/jam-merkle`, as translated by Aeneas, terminates
without panicking and returns exactly jam-lean's value, read through `Bridge.octets` (proved
injective). Functions taking a `Hasher` hold for every jam-lean hash function `H` the instance
refines (`Bridge.HashRefinesWith H inst.hash256`); the `_model` corollaries apply them to
jam-lean's own Blake2b (`Bridge.model`), so the hypothesis is satisfiable. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamMerkle

open jam_merkle Bridge

/-- A `HashRefinesWith H` hash returns, as octets, `H` of its input's octets. -/
theorem hash_octets {H : ByteArray → ByteArray} {f : Slice U8 → Result (Array U8 32#usize)}
    (hH : HashRefinesWith H f) (s : Slice U8) :
    ∃ r, f s = ok r ∧ octets r.val = (H ⟨(octets s.val).toArray⟩).toList := by
  obtain ⟨r, hr, hro⟩ := hH s
  refine ⟨r, hr, ?_⟩
  rw [octets_eq_byteArr, hro, Spec.toList_eq_data]; rfl

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem deref_val (w : alloc.vec.Vec U8) : (alloc.vec.Vec.deref w).val = w.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

/-- The loop of `extend`: appends `s[i..]`. -/
@[step] theorem extend_loop_spec (out : alloc.vec.Vec U8) (s : Slice U8) (i : Usize)
    (hi : i.val ≤ s.length) (hlen : out.length + (s.length - i.val) ≤ Usize.max) :
    extend_loop out s i ⦃ out' => out'.val = out.val ++ s.val.drop i.val ⦄ := by
  unfold extend_loop
  simp only [Slice.len]
  split
  · have hlt : i.val < s.length := by scalar_tac
    step*
    case hlen =>
      simp only [alloc.vec.Vec.length, out1_post, List.length_append, List.length_singleton]
      scalar_tac
    rw [out'_post, out1_post, i3_post, List.drop_eq_getElem_cons hlt, i2_post]; simp
  · have : i.val = s.length := by scalar_tac
    simp [this]
termination_by s.length - i.val
decreasing_by have : (1#usize).val = 1 := rfl; scalar_tac

@[step] theorem extend_spec (out : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : out.length + s.length ≤ Usize.max) :
    extend out s ⦃ out' => out'.val = out.val ++ s.val ⦄ := by
  unfold extend
  step*
  simpa using out'_post


@[step] theorem zero_hash_loop_spec (z : alloc.vec.Vec U8) (i : Usize) (hi : i.val ≤ 32)
    (hz : z.val = List.replicate i.val 0#u8) :
    zero_hash_loop z i ⦃ z' => z'.val = List.replicate 32 0#u8 ⦄ := by
  unfold zero_hash_loop
  split
  · step*
    rw [z1_post, hz, i1_post, List.replicate_succ']
  · have : i.val = 32 := by scalar_tac
    simp [hz, this]
termination_by 32 - i.val
decreasing_by have : (1#usize).val = 1 := rfl; scalar_tac

@[step] theorem zero_hash_spec : zero_hash ⦃ z => z.val = List.replicate 32 0#u8 ⦄ := by
  unfold zero_hash
  step*
  simp

/-- The items `v[lo..hi]` as jam-lean's list of octet sequences. -/
def items (v : Slice (alloc.vec.Vec U8)) (lo hi : Nat) : List (List UInt8) :=
  ((v.val.drop lo).take (hi - lo)).map fun x => octets x.val

theorem length_items (v : Slice (alloc.vec.Vec U8)) (lo hi : Nat) (hhi : hi ≤ v.length) :
    (items v lo hi).length = hi - lo := by
  have : hi ≤ v.val.length := hhi
  simp [items]; omega

theorem items_take (v : Slice (alloc.vec.Vec U8)) (lo h hi : Nat) (_hh : lo + h ≤ hi) :
    (items v lo hi).take h = items v lo (lo + h) := by
  simp only [items, ← List.map_take, List.take_take]
  congr 2; omega

theorem items_drop (v : Slice (alloc.vec.Vec U8)) (lo h hi : Nat) (hh : lo + h ≤ hi) :
    (items v lo hi).drop h = items v (lo + h) hi := by
  simp only [items, ← List.map_drop, List.drop_take, List.drop_drop]
  congr 2; omega

/-- $N$: given a `Hasher` refining `H`, the Rust `node fuel v lo hi` returns exactly
    `JAM.Merkle.node H fuel` of the items `v[lo..hi]`. Hypotheses: `lo ≤ hi ≤ |v|`, and every item
    is short enough that a `$node` message over two children fits a `usize`
    (`2 · |item| + 68 ≤ usize::MAX`). The result also satisfies that bound. -/
theorem node_spec {H : ByteArray → ByteArray} {T : Type} (inst : Hasher T)
    (hH : HashRefinesWith H inst.hash256) (v : Slice (alloc.vec.Vec U8))
    (hv : ∀ x ∈ v.val, 2 * x.length + 68 ≤ Usize.max) :
    ∀ (n : Nat) (fuel lo hi : Usize), fuel.val = n → lo.val ≤ hi.val → hi.val ≤ v.length →
      node inst fuel v lo hi ⦃ r =>
        octets r.val = JAM.Merkle.node H fuel.val (items v lo.val hi.val) ∧
        2 * r.length + 68 ≤ Usize.max ⦄ := by
  intro n
  induction n with
  | zero =>
    intro fuel lo hi hf hlo hhi
    unfold node
    step
    split
    · rename_i h0
      have hn : hi.val - lo.val = 0 := by rw [← n_post, h0]; rfl
      have hit : items v lo.val hi.val = [] := by
        rw [← List.length_eq_zero_iff, length_items _ _ _ hhi]; omega
      step*
      rw [hit, Spec.Merkle.node_nil]
      refine ⟨by simp [r_post, octets], ?_⟩
      simp only [alloc.vec.Vec.length, r_post, List.length_replicate]; scalar_tac
    split
    · rename_i h0 h1
      have hn : hi.val - lo.val = 1 := by rw [← n_post, h1]; rfl
      have hlt : lo.val < v.val.length := by have : hi.val ≤ v.val.length := hhi; omega
      step
      step
      have hit : items v lo.val hi.val = [octets v1.val] := by
        simp only [items, hn, v1_post, List.drop_eq_getElem_cons hlt, List.take_succ_cons,
          List.take_zero, List.map_cons, List.map_nil]
      rw [hit, Spec.Merkle.node_single, r_post, deref_val]
      refine ⟨by simp, ?_⟩
      simp only [alloc.vec.Vec.length, r_post, deref_val]
      exact hv _ (by rw [v1_post]; exact List.getElem_mem hlt)
    rename_i h0 h1
    have hn2 : 2 ≤ hi.val - lo.val := by
      have a : n.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      have b : n.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    have hl2 : 2 ≤ (items v lo.val hi.val).length := by rw [length_items _ _ _ hhi]; exact hn2
    split
    · rename_i hf0
      step*
      rw [hf, Spec.Merkle.node_zero _ _ hl2]
      refine ⟨by simp [r_post, octets], ?_⟩
      simp only [alloc.vec.Vec.length, r_post, List.length_replicate]; scalar_tac
    · rename_i hf0
      exfalso; apply hf0; apply UScalar.eq_of_val_eq; simp [hf]
  | succ m ih =>
    intro fuel lo hi hf hlo hhi
    unfold node
    step
    split
    · rename_i h0
      have hn : hi.val - lo.val = 0 := by rw [← n_post, h0]; rfl
      have hit : items v lo.val hi.val = [] := by
        rw [← List.length_eq_zero_iff, length_items _ _ _ hhi]; omega
      step*
      rw [hit, Spec.Merkle.node_nil]
      refine ⟨by simp [r_post, octets], ?_⟩
      simp only [alloc.vec.Vec.length, r_post, List.length_replicate]; scalar_tac
    split
    · rename_i h0 h1
      have hn : hi.val - lo.val = 1 := by rw [← n_post, h1]; rfl
      have hlt : lo.val < v.val.length := by have : hi.val ≤ v.val.length := hhi; omega
      step
      step
      have hit : items v lo.val hi.val = [octets v1.val] := by
        simp only [items, hn, v1_post, List.drop_eq_getElem_cons hlt, List.take_succ_cons,
          List.take_zero, List.map_cons, List.map_nil]
      rw [hit, Spec.Merkle.node_single, r_post, deref_val]
      refine ⟨by simp, ?_⟩
      simp only [alloc.vec.Vec.length, r_post, deref_val]
      exact hv _ (by rw [v1_post]; exact List.getElem_mem hlt)
    rename_i h0 h1
    have hn2 : 2 ≤ hi.val - lo.val := by
      have a : n.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      have b : n.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    have hl2 : 2 ≤ (items v lo.val hi.val).length := by rw [length_items _ _ _ hhi]; exact hn2
    split
    · rename_i hf0
      exfalso; rw [hf0] at hf; simp at hf
    · rename_i hf0
      have hhv : hi.val ≤ v.val.length := hhi
      step
      step
      step
      step
      step
      have hh : h.val = (hi.val - lo.val + 1) / 2 := by
        rw [h_post, i_post, i1_post, n_post]; omega
      have hm : i2.val = m := by rw [i2_post, hf]; rfl
      have hlh : lo.val ≤ i3.val := by rw [i3_post]; omega
      have hhh : i3.val ≤ hi.val := by rw [i3_post, hh]; omega
      step with ih i2 lo i3 hm hlh (by omega) as ⟨l, hl1, hlb⟩
      step with ih i2 i3 hi hm hhh hhi as ⟨r, hr1, hrb⟩
      have hld : (alloc.vec.Vec.deref l).length = l.length := by
        simp [Slice.length, deref_val, alloc.vec.Vec.length]
      have hrd : (alloc.vec.Vec.deref r).length = r.length := by
        simp [Slice.length, deref_val, alloc.vec.Vec.length]
      step*
      case hlen =>
        simp only [alloc.vec.Vec.length, hld, m3_post, m2_post, m1_post, m_post, List.length_append,
          List.length_singleton] at *
        simp; omega
      case hlen =>
        simp only [alloc.vec.Vec.length, hrd, m4_post, m3_post, m2_post, m1_post, m_post,
          List.length_append, List.length_singleton, deref_val] at *
        simp; omega
      · have hnew : (alloc.vec.Vec.new U8).val = [] := rfl
        rw [m2_post, m1_post, m_post, hnew]
        simp only [List.nil_append, List.length_append, List.length_singleton]
        have := usize_max_ge; omega
      obtain ⟨d, hd, hdo⟩ := hash_octets hH (alloc.vec.Vec.deref m5)
      simp only [lift, hd]
      step as ⟨res, res_post⟩
      have hlen : (items v lo.val hi.val).length = hi.val - lo.val := length_items _ _ _ hhi
      have hsplit : ((items v lo.val hi.val).length + 1) / 2 = h.val := by rw [hlen, hh]
      have ht : (items v lo.val hi.val).take h.val = items v lo.val i3.val := by
        rw [i3_post]; exact items_take _ _ _ _ (by omega)
      have hdr : (items v lo.val hi.val).drop h.val = items v i3.val hi.val := by
        rw [i3_post]; exact items_drop _ _ _ _ (by omega)
      have hdl : d.val.length = 32 := d.property
      have hnew : (alloc.vec.Vec.new U8).val = [] := rfl
      have hm5 : octets (alloc.vec.Vec.deref m5).val =
          [110, 111, 100, 101] ++ octets l.val ++ octets r.val := by
        rw [deref_val, m5_post, m4_post, deref_val, deref_val, m3_post, m2_post, m1_post, m_post, hnew]
        simp [octets]
      have hres : res.val = d.val := by rw [res_post, hnew, Array.val_to_slice]; rfl
      refine ⟨?_, ?_⟩
      · rw [hf, Spec.Merkle.node_succ _ _ _ hl2, hsplit, ht, hdr, ← hm, ← hl1, ← hr1,
          Spec.Merkle.nodePrefix_eq, hres, hdo, hm5]
      · have : res.length = 32 := by simp only [alloc.vec.Vec.length, hres, hdl]
        rw [this]
        have := usize_max_ge; omega

theorem items_all (v : Slice (alloc.vec.Vec U8)) :
    items v 0 v.length = v.val.map fun x => octets x.val := by
  simp [items, Slice.length]

/-- $\mathcal{M}_B$: given a `Hasher` refining `H`, the Rust `root v` returns exactly
    `JAM.Merkle.root H` of the items. Hypothesis: every item satisfies `2 · |item| + 68 ≤
    usize::MAX`, so that every `$node` message fits a `usize`. -/
theorem root_spec {H : ByteArray → ByteArray} {T : Type} (inst : Hasher T)
    (hH : HashRefinesWith H inst.hash256) (v : Slice (alloc.vec.Vec U8))
    (hv : ∀ x ∈ v.val, 2 * x.length + 68 ≤ Usize.max) :
    root inst v ⦃ r => octets r.val = JAM.Merkle.root H (v.val.map fun x => octets x.val) ⦄ := by
  unfold root
  simp only [Slice.len]
  split
  · rename_i h1
    have hl : v.val.length = 1 := by simpa using congrArg (·.val) h1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    step
    obtain ⟨d, hd, hdo⟩ := hash_octets hH (alloc.vec.Vec.deref v1)
    simp only [lift, hd]
    step as ⟨res, res_post⟩
    have hnew : (alloc.vec.Vec.new U8).val = [] := rfl
    have hv1 : v1 = x := by simp [v1_post, hx]
    rw [hx, List.map_cons, List.map_nil, Spec.Merkle.root_single, res_post, hnew,
      Array.val_to_slice, List.nil_append, hdo, deref_val, hv1]
  · rename_i h1
    have hl : v.val.length ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
    have := node_spec inst hH v hv v.length (Usize.ofNatCore v.val.length (by scalar_tac)) 0#usize
      (Usize.ofNatCore v.val.length (by scalar_tac)) (by simp [Slice.length]) (by simp)
      (by simp [Slice.length])
    apply WP.spec_mono this
    rintro r ⟨hr, -⟩
    rw [hr, Spec.Merkle.root_ne _ _ (by simpa using hl)]
    simp [items]

/-- The hash hypothesis of `node_spec` is satisfiable: with `Bridge.model` (jam-lean's own
    Blake2b) as the `Hasher`, the theorem applies. -/
theorem root_model (v : Slice (alloc.vec.Vec U8)) (hv : ∀ x ∈ v.val, 2 * x.length + 68 ≤ Usize.max) :
    root (⟨Bridge.model⟩ : Hasher Unit) v ⦃ r =>
      octets r.val = JAM.Merkle.root JAM.Blake2b.hash256 (v.val.map fun x => octets x.val) ⦄ :=
  root_spec ⟨Bridge.model⟩ Bridge.hashRefines_model v hv

end Refines.JamMerkle
