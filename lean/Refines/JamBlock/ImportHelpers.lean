import Generated.JamBlock.Funs
import Refines.JamStatistics
import Refines.JamSafrole.Basic
import Bridge.JamBlockState
import Refines.JamBlock.Anchor
import Refines.JamCollections

/-! # Specs of `import_block_with`'s helpers (`crates/jam-block/src/import.rs`)

The copies (`copy_hashes`, `clone_recents`), the validator Ed25519 keys (`eds`) and the header-mark
comparisons (`hashes_eq` for $\mathbf{H}_O$), each stated as the jam-lean expression
`JAM.importBlockWith` computes in its place. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamBlock.Import

open jam_block Bridge Bridge.JamSafrole

/-- A 32-octet hash, as Aeneas translates `[u8; 32]`. -/
abbrev Hash32 := Std.Array U8 32#usize

theorem eds_loop_spec (k : Slice (Std.Array U8 336#usize)) (out : alloc.vec.Vec (Std.Array U8 32#usize))
    (i : Usize) (hi : i.val ≤ k.val.length) (hout : out.val.length = i.val) :
    import.eds_loop k out i ⦃ r => r.val.map alist =
      out.val.map alist ++ ((k.val.drop i.val).map alist).map JAM.ValidatorKey.ed ∧
      r.val.length = k.val.length ⦄ := by
  unfold import.eds_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step as ⟨e, he⟩
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with eds_loop_spec k out1 i2 (by scalar_tac) (by simp [hout1]; scalar_tac) as ⟨r, hr, hl⟩
    refine ⟨?_, hl⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp [← ha, he]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp; scalar_tac
termination_by k.val.length - i.val
decreasing_by scalar_decr_tac

/-- `eds k` = $[k_e \mid k \leftarrow \mathbf{k}]$ (jam-lean's `k.map ValidatorKey.ed`). -/
@[step] theorem eds_spec (k : Slice (Std.Array U8 336#usize)) :
    import.eds k ⦃ r => r.val.map alist = (k.val.map alist).map JAM.ValidatorKey.ed ⦄ := by
  unfold import.eds
  step with eds_loop_spec k (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr, _⟩
  simpa using hr

theorem copy_hashes_loop_spec (hs : Slice Hash32) (out : alloc.vec.Vec Hash32) (i : Usize) (hi : i.val ≤ hs.val.length) (hout : out.val.length = i.val) :
    import.copy_hashes_loop hs out i ⦃ r => r.val = out.val ++ hs.val.drop i.val ⦄ := by
  unfold import.copy_hashes_loop
  dsimp only
  split
  · step as ⟨a, ha⟩
    have hcap : out.length < Usize.max := by have := hs.property; scalar_tac
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with copy_hashes_loop_spec hs out1 i2 (by scalar_tac) (by simp [hout1, hout, hi2]) as ⟨r, hr⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp [← ha]
  · simp only [WP.spec_ok]
    have : hs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by hs.val.length - i.val
decreasing_by scalar_decr_tac

/-- `copy_hashes hs` is a copy of `hs`. -/
@[step] theorem copy_hashes_spec (hs : Slice (Std.Array U8 32#usize)) :
    import.copy_hashes hs ⦃ r => r.val = hs.val ⦄ := by
  unfold import.copy_hashes
  step with copy_hashes_loop_spec hs (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) as ⟨r, hr⟩
  simpa using hr

theorem hashes_eq_loop_spec (a b : Slice (Std.Array U8 32#usize)) (i : Usize)
    (hl : a.val.length = b.val.length) (hi : i.val ≤ a.val.length)
    (hpre : (a.val.take i.val).map hashList = (b.val.take i.val).map hashList) :
    import.hashes_eq_loop a b i ⦃ r => r = (a.val.map hashList == b.val.map hashList) ⦄ := by
  unfold import.hashes_eq_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with Refines.JamStatistics.hash_eq_spec x y as ⟨c, hc⟩
    split
    · rename_i hct
      step as ⟨i2, hi2⟩
      apply hashes_eq_loop_spec a b i2 hl (by scalar_tac)
      rw [hi2, List.take_add_one, List.take_add_one, List.map_append, List.map_append, hpre]
      rw [hct, eq_comm, beq_iff_eq] at hc
      simp [List.getElem?_eq_getElem (show i.val < a.val.length by scalar_tac),
        List.getElem?_eq_getElem (show i.val < b.val.length by scalar_tac), ← hx, ← hy, hc]
    · rename_i hcf
      simp only [WP.spec_ok]
      simp only [Bool.not_eq_true] at hcf
      rw [hcf, eq_comm, beq_eq_false_iff_ne] at hc
      symm; rw [beq_eq_false_iff_ne]
      intro he
      apply hc
      have := congrArg (·[i.val]?) he
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.val < a.val.length by scalar_tac),
        List.getElem?_eq_getElem (show i.val < b.val.length by scalar_tac), Option.map_some,
        Option.some.injEq] at this
      rw [hx, hy]; exact this
  · simp only [WP.spec_ok]
    have h1 : i.val = a.val.length := by scalar_tac
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hpre
    simp [hpre]
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

/-- `hashes_eq a b` decides jam-lean's comparison of two hash sequences (as octet lists). -/
@[step] theorem hashes_eq_spec (a b : Slice (Std.Array U8 32#usize)) :
    import.hashes_eq a b ⦃ r => r = (a.val.map hashList == b.val.map hashList) ⦄ := by
  unfold import.hashes_eq
  dsimp only
  split
  · rename_i hne
    simp only [WP.spec_ok]
    symm; rw [beq_eq_false_iff_ne]
    intro he
    have := congrArg List.length he
    simp only [List.length_map] at this
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne; scalar_tac
  · exact hashes_eq_loop_spec a b 0#usize (by scalar_tac) (by simp) (by simp)

/-! ### Element-wise comparison loops -/

/-- One step of an element-wise comparison: equal keys at `i` extend the equal prefix. -/
theorem prefix_step {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (a b : List α) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) (hpre : (a.take i).map f = (b.take i).map f)
    (he : f a[i] = f b[i]) : (a.take (i + 1)).map f = (b.take (i + 1)).map f := by
  rw [List.take_add_one, List.take_add_one, List.map_append, List.map_append, hpre,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  simp [he]

/-- One step of an element-wise comparison: different keys at `i` make the lists differ. -/
theorem prefix_ne {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (a b : List α) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) (hne : f a[i] ≠ f b[i]) :
    (a.map f == b.map f) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  apply hne
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    Option.map_some, Option.some.injEq] at this
  exact this

/-- The end of an element-wise comparison: an equal prefix of the whole length. -/
theorem prefix_done {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (a b : List α) (i : Nat)
    (hl : a.length = b.length) (hi : a.length ≤ i) (hpre : (a.take i).map f = (b.take i).map f) :
    (a.map f == b.map f) = true := by
  rw [List.take_of_length_le hi, List.take_of_length_le (by omega)] at hpre
  simp [hpre]

/-- Different lengths make the lists differ. -/
theorem len_ne {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) (a b : List α) (h : a.length ≠ b.length) :
    (a.map f == b.map f) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  exact h (by simpa using congrArg List.length he)

/-- A ticket's key in jam-lean's $\mathbf{H}_W$ comparison. -/
def ticketKey (t : jam_codec.Ticket) : List UInt8 × Nat := (hashList t.id, t.attempt.val)

theorem tickets_mark_eq_loop_spec (x y : alloc.vec.Vec jam_codec.Ticket) (i : Usize)
    (hl : x.val.length = y.val.length) (hi : i.val ≤ x.val.length)
    (hpre : (x.val.take i.val).map ticketKey = (y.val.take i.val).map ticketKey) :
    import.tickets_mark_eq_loop x y i ⦃ r => r = (x.val.map ticketKey == y.val.map ticketKey) ⦄ := by
  unfold import.tickets_mark_eq_loop
  dsimp only
  have ha : i.val < x.val.length → i.val < y.val.length := fun h => hl ▸ h
  split
  · step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    step with Refines.JamStatistics.hash_eq_spec t.id u.id as ⟨c, hc⟩
    have hx : i.val < x.val.length := by scalar_tac
    split
    · split
      · simp only [WP.spec_ok]
        rename_i hc1 hne
        symm; apply prefix_ne _ _ _ i.val hx (ha hx)
        simp only [ticketKey, ← ht, ← hu, ne_eq, Prod.mk.injEq, not_and]
        intro _ h
        simp only [bne_iff_ne, ne_eq] at hne
        exact hne (UScalar.eq_of_val_eq h)
      · rename_i hc1 heq
        step as ⟨i2, hi2⟩
        apply tickets_mark_eq_loop_spec x y i2 hl (by scalar_tac)
        rw [hi2]
        apply prefix_step _ _ _ _ hx (ha hx) hpre
        simp only [ticketKey, ← ht, ← hu, Prod.mk.injEq]
        rw [hc1, eq_comm, beq_iff_eq] at hc
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
        exact ⟨hc, by rw [heq]⟩
    · simp only [WP.spec_ok]
      rename_i hcf
      simp only [Bool.not_eq_true] at hcf
      rw [hcf, eq_comm, beq_eq_false_iff_ne] at hc
      symm; apply prefix_ne _ _ _ i.val hx (ha hx)
      simp only [ticketKey, ← ht, ← hu, ne_eq, Prod.mk.injEq, not_and]
      exact fun h => absurd h hc
  · simp only [WP.spec_ok]
    exact (prefix_done _ _ _ i.val hl (by scalar_tac) hpre).symm
termination_by x.val.length - i.val
decreasing_by scalar_decr_tac

/-- `tickets_mark_eq` decides jam-lean's $\mathbf{H}_W$ check (`importBlockWith`'s `match` on
    `H.winnersMark` and Safrole's tickets marker), on the bridged markers. -/
@[step] theorem tickets_mark_eq_spec (a b : Option (alloc.vec.Vec jam_codec.Ticket)) :
    import.tickets_mark_eq a b ⦃ r => r =
      (match a.map (fun ts => ts.val.map ticket), b.map (fun ts => ts.val.map ticket) with
       | none, none => true
       | some a, some b => a.map (fun t => (t.id.toList, t.attempt)) ==
           b.map (fun t => (t.id.toList, t.attempt))
       | _, _ => false) ⦄ := by
  have key : ∀ ts : alloc.vec.Vec jam_codec.Ticket,
      (ts.val.map ticket).map (fun t => (t.id.toList, t.attempt)) = ts.val.map ticketKey := by
    intro ts; simp [ticketKey, ticket, hashList]
  unfold import.tickets_mark_eq
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [Option.map_none, Option.map_some]
  · simp
  · simp
  · simp
  · rw [key, key]
    split
    · rename_i hne
      simp only [WP.spec_ok]
      simp only [bne_iff_ne, ne_eq] at hne
      exact (len_ne _ _ _ (fun h => hne (by scalar_tac))).symm
    · exact tickets_mark_eq_loop_spec x y 0#usize (by scalar_tac) (by simp) (by simp)

/-- A validator's key pair in jam-lean's $\mathbf{H}_E$ comparison. -/
def vkKey (k : jam_codec.ValidatorKeys) : List UInt8 × List UInt8 :=
  (hashList k.bandersnatch, hashList k.ed25519)

theorem epoch_mark_eq_loop_spec (x y : alloc.vec.Vec jam_codec.ValidatorKeys) (i : Usize)
    (hl : x.val.length = y.val.length) (hi : i.val ≤ x.val.length)
    (hpre : (x.val.take i.val).map vkKey = (y.val.take i.val).map vkKey) :
    import.epoch_mark_eq_loop x y i ⦃ r => r = (x.val.map vkKey == y.val.map vkKey) ⦄ := by
  unfold import.epoch_mark_eq_loop
  dsimp only
  have ha : i.val < x.val.length → i.val < y.val.length := fun h => hl ▸ h
  split
  · step as ⟨t, ht⟩
    step as ⟨u, hu⟩
    have hx : i.val < x.val.length := by scalar_tac
    step with Refines.JamStatistics.hash_eq_spec t.bandersnatch u.bandersnatch as ⟨c, hc⟩
    split
    · rename_i hc1
      rw [hc1, eq_comm, beq_iff_eq] at hc
      step with Refines.JamStatistics.hash_eq_spec t.ed25519 u.ed25519 as ⟨d, hd⟩
      split
      · rename_i hd1
        rw [hd1, eq_comm, beq_iff_eq] at hd
        step as ⟨i2, hi2⟩
        apply epoch_mark_eq_loop_spec x y i2 hl (by scalar_tac)
        rw [hi2]
        apply prefix_step _ _ _ _ hx (ha hx) hpre
        simp only [vkKey, ← ht, ← hu, hc, hd]
      · rename_i hd1
        simp only [Bool.not_eq_true] at hd1
        rw [hd1, eq_comm, beq_eq_false_iff_ne] at hd
        simp only [WP.spec_ok]
        symm; apply prefix_ne _ _ _ i.val hx (ha hx)
        simp only [vkKey, ← ht, ← hu, ne_eq, Prod.mk.injEq, not_and]
        exact fun _ h => hd h
    · rename_i hc1
      simp only [Bool.not_eq_true] at hc1
      rw [hc1, eq_comm, beq_eq_false_iff_ne] at hc
      simp only [WP.spec_ok]
      symm; apply prefix_ne _ _ _ i.val hx (ha hx)
      simp only [vkKey, ← ht, ← hu, ne_eq, Prod.mk.injEq, not_and]
      exact fun h => absurd h hc
  · simp only [WP.spec_ok]
    exact (prefix_done _ _ _ i.val hl (by scalar_tac) hpre).symm
termination_by x.val.length - i.val
decreasing_by scalar_decr_tac

/-- `epoch_mark_eq` decides jam-lean's $\mathbf{H}_E$ check (`importBlockWith`'s `match` on
    `H.epochMark` and Safrole's epoch marker), on the bridged markers. -/
@[step] theorem epoch_mark_eq_spec (a b : Option jam_codec.EpochMark) :
    import.epoch_mark_eq a b ⦃ r => r =
      (match a.map epochMark, b.map epochMark with
       | none, none => true
       | some a, some b => a.entropy == b.entropy && a.ticketsEntropy == b.ticketsEntropy &&
           a.validators.map (fun (x, y) => (x.toList, y.toList)) ==
             b.validators.map (fun (x, y) => (x.toList, y.toList))
       | _, _ => false) ⦄ := by
  have key : ∀ m : jam_codec.EpochMark,
      (epochMark m).validators.map (fun (x, y) => (x.toList, y.toList)) = m.validators.val.map vkKey := by
    intro m; simp [vkKey, epochMark, validatorKeys, hashList]
  unfold import.epoch_mark_eq
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [Option.map_none, Option.map_some]
  · simp
  · simp
  · simp
  · rw [key, key]
    simp only [epochMark, Refines.JamBlock.Anchor.ablob_beq]
    step with Refines.JamStatistics.hash_eq_spec x.entropy y.entropy as ⟨c, hc⟩
    split
    · rename_i hc1
      rw [← hc, hc1, Bool.true_and]
      step with Refines.JamStatistics.hash_eq_spec x.tickets_entropy y.tickets_entropy as ⟨d, hd⟩
      split
      · rename_i hd1
        rw [← hd, hd1, Bool.true_and]
        split
        · rename_i hne
          simp only [WP.spec_ok]
          simp only [bne_iff_ne, ne_eq] at hne
          exact (len_ne _ _ _ (fun h => hne (by scalar_tac))).symm
        · exact epoch_mark_eq_loop_spec x.validators y.validators 0#usize (by scalar_tac) (by simp) (by simp)
      · rename_i hd1
        simp only [Bool.not_eq_true] at hd1
        simp [← hd, hd1]
    · rename_i hc1
      simp only [Bool.not_eq_true] at hc1
      simp [← hc, hc1]

/-! ### Copies of β_H -/

/-- `clone_recent b` is `b`. -/
@[step] theorem clone_recent_spec (b : jam_codec.RecentBlock) : import.clone_recent b ⦃ r => r = b ⦄ := by
  unfold import.clone_recent
  have h := Refines.JamCollections.cloneId_sortedMap jam_collections.ArrayU832.Insts.Jam_collectionsKey
    (Refines.JamCollections.cloneId_array Refines.JamCollections.cloneId_u8) b.reported
  simp only at h
  simp only [h, bind_ok, WP.spec_ok]

theorem clone_recents_loop_spec (hs : Slice jam_codec.RecentBlock) (out : alloc.vec.Vec jam_codec.RecentBlock)
    (i : Usize) (hi : i.val ≤ hs.val.length) (hout : out.val.length = i.val) :
    import.clone_recents_loop hs out i ⦃ r => r.val = out.val ++ hs.val.drop i.val ⦄ := by
  unfold import.clone_recents_loop
  dsimp only
  split
  · step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    have hcap : out.length < Usize.max := by have := hs.property; scalar_tac
    step as ⟨out1, hout1⟩
    step as ⟨i2, hi2⟩
    step with clone_recents_loop_spec hs out1 i2 (by scalar_tac) (by simp [hout1, hout, hi2]) as ⟨r, hr⟩
    rw [hr, hout1, hi2, List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp [hc, ← ha]
  · simp only [WP.spec_ok]
    have : hs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by hs.val.length - i.val
decreasing_by scalar_decr_tac

/-- `clone_recents h` is a copy of `h`. -/
@[step] theorem clone_recents_spec (hs : Slice jam_codec.RecentBlock) :
    import.clone_recents hs ⦃ r => r.val = hs.val ⦄ := by
  unfold import.clone_recents
  apply WP.spec_mono (clone_recents_loop_spec hs _ 0#usize (by simp) (by simp))
  intro r hr; simpa using hr

end Refines.JamBlock.Import
