import Generated.JamBlock.Funs
import Refines.JamStatistics
import Refines.JamBlock.Encode
import Bridge.JamReports
import Spec.BlockImport

/-! # The ancestor set as a lookup-anchor instance (`crates/jam-block/src/anchor.rs`)

* `ancestry_spec`: `ancestry ancestors h` returns, without panicking, one entry per header of
  `ancestors` and one for `h`, each holding that header's timeslot, hash, parent and prior state root
  (`EntryOf`).
* `ancestry_anchorRefines`: the instance's `known` on that value is jam-lean's
  `lookupAnchorKnown (ancestors ++ [h])` (GP v0.8.1 eq. 11.38) of every bridged context
  (`Bridge.AnchorRefines`), for any `Blake2b256` instance satisfying `Bridge.HashRefines` and headers
  whose encodings fit a `usize`. This is the witness that block import's anchor condition is
  satisfiable: import builds this value itself, so the import theorem carries no anchor hypothesis. -/

open Aeneas Aeneas.Std Result
open Bridge Bridge.JamCollections jam_block

namespace Refines.JamBlock.Anchor

abbrev Hash32 := Std.Array U8 32#usize

theorem copy_hash_loop_spec (h out : Hash32) (i : Usize) (hi : i.val ≤ 32)
    (hpre : ∀ j (hj : j < i.val), out.val[j]'(by scalar_tac) = h.val[j]'(by scalar_tac)) :
    anchor.copy_hash_loop h out i ⦃ r => r = h ⦄ := by
  unfold anchor.copy_hash_loop
  split
  · step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, hi2⟩
    apply copy_hash_loop_spec h a i2 (by scalar_tac)
    intro j hj
    subst ha
    simp only [Std.Array.set_val_eq, List.getElem_set]
    split
    · subst_vars; simp_all
    · exact hpre j (by scalar_tac)
  · simp only [WP.spec_ok]
    exact Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => hpre j (by scalar_tac))
termination_by 32 - i.val
decreasing_by scalar_tac

@[step] theorem copy_hash_spec (h : Hash32) : anchor.copy_hash h ⦃ r => r = h ⦄ := by
  unfold anchor.copy_hash
  exact copy_hash_loop_spec h _ 0#usize (by simp) (fun j hj => by simp at hj)

/-- An entry holds header `h`'s timeslot, hash, parent and prior state root. -/
structure EntryOf (e : anchor.AncEntry) (h : jam_codec.Header) : Prop where
  slot : e.slot = h.slot
  hash : octets32 e.hash = (header h).hash
  parent : e.parent = h.parent
  root : e.prior_state_root = h.prior_state_root

@[step] theorem entry_of_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (h : jam_codec.Header) (hfit : (header h).encode.length ≤ Usize.max) :
    anchor.entry_of inst h ⦃ e => EntryOf e h ⦄ := by
  unfold anchor.entry_of
  step with Refines.JamBlock.header_hash_spec inst hH h hfit as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  exact ⟨rfl, ha, ha1, ha2⟩

/-- One entry per header, in order. -/
def Entries (es : List anchor.AncEntry) (hs : List jam_codec.Header) : Prop :=
  ∃ hl : es.length = hs.length, ∀ j (hj : j < es.length), EntryOf es[j] (hs[j]'(hl ▸ hj))

theorem ancestry_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (anc : Slice jam_codec.Header) (hfit : ∀ h ∈ anc.val, (header h).encode.length ≤ Usize.max)
    (entries : alloc.vec.Vec anchor.AncEntry) (i : Usize) (hi : i.val ≤ anc.length)
    (hpre : Entries entries.val (anc.val.take i.val)) :
    anchor.ancestry_loop inst anc entries i ⦃ r => Entries r.val anc.val ⦄ := by
  unfold anchor.ancestry_loop
  dsimp only
  split
  · obtain ⟨hl, hp⟩ := hpre
    step as ⟨h, hh⟩
    step with entry_of_spec inst hH h (hfit h (by rw [hh]; exact List.getElem_mem _)) as ⟨ae, hae⟩
    have hcap : entries.length < Usize.max := by
      have := anc.property; simp at hl; scalar_tac
    step as ⟨e1, he1⟩
    step as ⟨i2, hi2⟩
    apply ancestry_loop_spec inst hH anc hfit e1 i2 (by scalar_tac)
    simp at hl
    refine ⟨by simp [he1, hi2]; scalar_tac, fun j hj => ?_⟩
    simp only [he1, List.getElem_append, List.getElem_take]
    split
    · have := hp j (by assumption)
      simpa [List.getElem_take] using this
    · have : j = i.val := by simp [he1] at hj; scalar_tac
      subst this
      simp only [List.getElem_singleton]
      simpa [hl, ← hh] using hae
  · simp only [WP.spec_ok]
    have : anc.val.take i.val = anc.val := List.take_of_length_le (by scalar_tac)
    rw [this] at hpre
    exact hpre
termination_by anc.length - i.val
decreasing_by scalar_decr_tac

/-- `ancestry ancestors h` holds one entry per header of `ancestors`, then one for `h`. -/
@[step] theorem ancestry_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (anc : Slice jam_codec.Header) (h : jam_codec.Header)
    (hfit : ∀ g ∈ anc.val ++ [h], (header g).encode.length ≤ Usize.max) :
    anchor.ancestry inst anc h ⦃ a => Entries a.entries.val anc.val ∧ EntryOf a.own h ⦄ := by
  unfold anchor.ancestry
  step with ancestry_loop_spec inst hH anc (fun g hg => hfit g (by simp [hg])) (alloc.vec.Vec.new _) 0#usize (by simp)
    ⟨by simp, fun j hj => by simp at hj⟩ as ⟨es, hes⟩
  step with entry_of_spec inst hH h (hfit h (by simp)) as ⟨e, he⟩
  exact ⟨hes, he⟩

/-- $h'_P = p \wedge h'_R = r$ on an entry. -/
def childB (e : anchor.AncEntry) (p r : Hash32) : Bool :=
  hashList e.parent == hashList p && hashList e.prior_state_root == hashList r

@[step] theorem child_ok_spec (e : anchor.AncEntry) (p r : Hash32) :
    anchor.child_ok e p r ⦃ b => b = childB e p r ⦄ := by
  unfold anchor.child_ok childB
  step with Refines.JamStatistics.hash_eq_spec as ⟨b, hb⟩
  split
  · step with Refines.JamStatistics.hash_eq_spec as ⟨c, hc⟩
    simp_all
  · simp_all

theorem has_child_loop_spec (a : anchor.Ancestry) (p r : Hash32) (i : Usize)
    (hi : i.val ≤ a.entries.length) :
    anchor.has_child_loop a p r i ⦃ b => b = (a.entries.val.drop i.val ++ [a.own]).any (childB · p r) ⦄ := by
  unfold anchor.has_child_loop
  dsimp only
  split
  · step as ⟨e, he⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    rw [List.cons_append, List.any_cons, ← he, ← hb]
    split
    · simp_all
    · step as ⟨i2, hi2⟩
      step with has_child_loop_spec a p r i2 (by scalar_tac) as ⟨c, hc⟩
      rw [hc, hi2]; simp_all
  · step as ⟨b, hb⟩
    have : a.entries.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, hb]
termination_by a.entries.length - i.val
decreasing_by scalar_decr_tac

/-- Eq. 11.38 with the anchor header fixed, on entries. -/
def anchorB (a : anchor.Ancestry) (e : anchor.AncEntry) (x : jam_codec.RefineContext) : Bool :=
  e.slot.val == x.lookup_anchor_slot.val && hashList e.hash == hashList x.lookup_anchor_hash &&
    (a.entries.val ++ [a.own]).any (childB · e.hash x.lookup_anchor_state_root)

@[step] theorem anchor_ok_spec (a : anchor.Ancestry) (e : anchor.AncEntry) (x : jam_codec.RefineContext) :
    anchor.anchor_ok a e x ⦃ b => b = anchorB a e x ⦄ := by
  unfold anchor.anchor_ok anchorB
  split
  · step with Refines.JamStatistics.hash_eq_spec as ⟨b, hb⟩
    split
    · step with has_child_loop_spec a _ _ 0#usize (by simp) as ⟨c, hc⟩
      have he : e.slot.val = x.lookup_anchor_slot.val := by simp_all
      simp_all
    · simp_all
  · have : ¬ e.slot.val = x.lookup_anchor_slot.val := fun h => by
      apply ‹¬ e.slot = x.lookup_anchor_slot›; exact UScalar.eq_of_val_eq h
    simp [this]

theorem known_loop_spec (a : anchor.Ancestry) (x : jam_codec.RefineContext) (i : Usize)
    (hi : i.val ≤ a.entries.length) :
    anchor.Ancestry.Insts.Jam_reportsLookupAnchor.known_loop a x i ⦃ b =>
      b = (a.entries.val.drop i.val ++ [a.own]).any (anchorB a · x) ⦄ := by
  unfold anchor.Ancestry.Insts.Jam_reportsLookupAnchor.known_loop
  dsimp only
  split
  · step as ⟨e, he⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    rw [List.cons_append, List.any_cons, ← he, ← hb]
    split
    · simp_all
    · step as ⟨i2, hi2⟩
      step with known_loop_spec a x i2 (by scalar_tac) as ⟨c, hc⟩
      rw [hc, hi2]; simp_all
  · step as ⟨b, hb⟩
    have : a.entries.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
    simp [this, hb]
termination_by a.entries.length - i.val
decreasing_by scalar_decr_tac

theorem ablob_beq (a b : Hash32) : (ablob a == ablob b) = (hashList a == hashList b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h; simp only [hashList, h]
  · intro h
    simp only [hashList, ablob_toList] at h
    unfold ablob; rw [h]

theorem any_entries {es : List anchor.AncEntry} {hs : List jam_codec.Header} (h : Entries es hs)
    (f : anchor.AncEntry → Bool) (g : JAM.Header → Bool)
    (hfg : ∀ e k, EntryOf e k → f e = g (header k)) : es.any f = (hs.map header).any g := by
  induction es generalizing hs with
  | nil => obtain ⟨hl, -⟩ := h; cases hs <;> simp_all
  | cons e es ih =>
    obtain ⟨hl, hp⟩ := h
    cases hs with
    | nil => simp at hl
    | cons k ks =>
      simp only [List.any_cons, List.map_cons]
      rw [hfg e k (hp 0 (by simp)),
        ih ⟨by simpa using hl, fun j hj => hp (j + 1) (by simp; omega)⟩]

/-- **The ancestor set's `known` is jam-lean's `lookupAnchorKnown`** of the headers it was built
    from, the retained headers then the block's own, on every bridged context. -/
theorem ancestry_anchorRefines (a : anchor.Ancestry) (anc : List jam_codec.Header) (h : jam_codec.Header)
    (hes : Entries a.entries.val anc) (ho : EntryOf a.own h) :
    AnchorRefines (anchor.Ancestry.Insts.Jam_reportsLookupAnchor.known a)
      (JAM.lookupAnchorKnown ((anc ++ [h]).map header)) := by
  intro x
  apply WP.spec_mono (known_loop_spec a x 0#usize (by simp))
  intro b hb
  rw [hb, Spec.BlockImport.lookupAnchorKnown_eq]
  have hes' : Entries (a.entries.val ++ [a.own]) (anc ++ [h]) := by
    obtain ⟨hl, hp⟩ := hes
    refine ⟨by simp [hl], fun j hj => ?_⟩
    by_cases hj' : j < a.entries.val.length
    · rw [List.getElem_append_left hj', List.getElem_append_left (hl ▸ hj')]
      exact hp j hj'
    · have : j = a.entries.val.length := by simp at hj; omega
      subst this
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa [hl] using ho
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, List.drop_zero]
  apply any_entries hes'
  intro e k hek
  simp only [anchorB]
  have hh : hashList e.hash = (header k).hash := by rw [hashList_eq_octets32]; exact hek.hash
  rw [hek.slot, hh, any_entries hes' _ (fun h' => h'.parent.toList == (header k).hash &&
    h'.priorStateRoot == (refineContext x).lookupAnchorStateRoot) (fun e' k' hk' => ?_)]
  · rfl
  · simp only [childB]
    rw [hk'.parent, hk'.root, hh, ← ablob_beq k'.prior_state_root]
    rfl

/-- **The anchor value block import builds satisfies `AnchorRefines`** for jam-lean's
    `lookupAnchorKnown (ancestors ++ [H])` (`JAM.importBlockWith`'s anchor condition). -/
theorem ancestry_known {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (anc : Slice jam_codec.Header) (h : jam_codec.Header)
    (hfit : ∀ g ∈ anc.val ++ [h], (header g).encode.length ≤ Usize.max) :
    anchor.ancestry inst anc h ⦃ a => AnchorRefines (anchor.Ancestry.Insts.Jam_reportsLookupAnchor.known a)
      (JAM.lookupAnchorKnown ((anc.val ++ [h]).map header)) ⦄ :=
  WP.spec_mono (ancestry_spec inst hH anc h hfit) fun a ⟨hes, ho⟩ => ancestry_anchorRefines a _ h hes ho

end Refines.JamBlock.Anchor
