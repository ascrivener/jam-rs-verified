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

/-! ### `known_packages` (jam-lean `knownPackages`) -/

@[local simp] private theorem deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  unfold alloc.vec.Vec.deref; simp

/-- The package hashes `known_packages` collects, in its order: β_H's reported keys, ξ, ω, ρ. -/
def pkList (s : jam_block.state.State) : List Hash32 :=
  s.recent_history.val.flatMap (fun b => b.reported.val.map (·.key)) ++
    s.accumulated.val.flatMap (·.val) ++
    s.ready.val.flatMap (fun q => q.val.map (·.report.spec.package_hash)) ++
    s.avail.val.filterMap (·.map (·.guarantee.report.spec.package_hash))

/-- **Capacity (physical; to be derived from the length invariants)**: the collected package hashes
    fit in a `Vec`. -/
def KnownFits (s : jam_block.state.State) : Prop := (pkList s).length ≤ Usize.max

/-- `KnownFits` is satisfiable: it holds when β_H, ξ, ω and ρ hold no package hash, e.g. at
    genesis. -/
theorem knownFits_of_empty (s : jam_block.state.State) (h1 : s.recent_history.val = [])
    (h2 : s.accumulated.val = []) (h3 : s.ready.val = []) (h4 : s.avail.val = []) :
    KnownFits s := by
  simp [KnownFits, pkList, h1, h2, h3, h4]

theorem push_keys_loop_spec (hs : alloc.vec.Vec Hash32) (a : Slice (jam_collections.Entry Hash32 Hash32)) (j : Usize)
    (hj : j.val ≤ a.val.length) (hcap : hs.val.length + (a.val.length - j.val) ≤ Usize.max) :
    import.push_keys_loop hs a j ⦃ o => o.val = hs.val ++ (a.val.drop j.val).map (·.key) ⦄ := by
  unfold import.push_keys_loop
  dsimp only
  split
  · step as ⟨x, hx⟩
    have hc : hs.length < Usize.max := by scalar_tac
    step as ⟨hs1, hhs1⟩
    step as ⟨j1, hj1⟩
    step with push_keys_loop_spec hs1 a j1 (by scalar_tac) (by simp [hhs1, hj1]; scalar_tac) as ⟨o, ho⟩
    rw [ho, hhs1, hj1, List.drop_eq_getElem_cons (i := j.val) (by scalar_tac)]
    simp only [hx, List.map_cons, List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ j.val by scalar_tac)]
termination_by a.val.length - j.val
decreasing_by scalar_decr_tac

theorem push_hashes_loop_spec (hs : alloc.vec.Vec Hash32) (a : Slice Hash32) (j : Usize)
    (hj : j.val ≤ a.val.length) (hcap : hs.val.length + (a.val.length - j.val) ≤ Usize.max) :
    import.push_hashes_loop hs a j ⦃ o => o.val = hs.val ++ (a.val.drop j.val).map id ⦄ := by
  unfold import.push_hashes_loop
  dsimp only
  split
  · step as ⟨x, hx⟩
    have hc : hs.length < Usize.max := by scalar_tac
    step as ⟨hs1, hhs1⟩
    step as ⟨j1, hj1⟩
    step with push_hashes_loop_spec hs1 a j1 (by scalar_tac) (by simp [hhs1, hj1]; scalar_tac) as ⟨o, ho⟩
    rw [ho, hhs1, hj1, List.drop_eq_getElem_cons (i := j.val) (by scalar_tac)]
    simp only [hx, List.map_cons, List.append_assoc, List.singleton_append, id_eq]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ j.val by scalar_tac)]
termination_by a.val.length - j.val
decreasing_by scalar_decr_tac

theorem push_ready_loop_spec (hs : alloc.vec.Vec Hash32) (a : Slice jam_accumulate.accumulation.ReadyEntry) (j : Usize)
    (hj : j.val ≤ a.val.length) (hcap : hs.val.length + (a.val.length - j.val) ≤ Usize.max) :
    import.push_ready_loop hs a j ⦃ o => o.val = hs.val ++ (a.val.drop j.val).map (·.report.spec.package_hash) ⦄ := by
  unfold import.push_ready_loop
  dsimp only
  split
  · step as ⟨x, hx⟩
    have hc : hs.length < Usize.max := by scalar_tac
    step as ⟨hs1, hhs1⟩
    step as ⟨j1, hj1⟩
    step with push_ready_loop_spec hs1 a j1 (by scalar_tac) (by simp [hhs1, hj1]; scalar_tac) as ⟨o, ho⟩
    rw [ho, hhs1, hj1, List.drop_eq_getElem_cons (i := j.val) (by scalar_tac)]
    simp only [hx, List.map_cons, List.append_assoc, List.singleton_append]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show a.val.length ≤ j.val by scalar_tac)]
termination_by a.val.length - j.val
decreasing_by scalar_decr_tac

theorem known_packages_loop1_spec (v : alloc.vec.Vec jam_codec.HashSet) (hs : alloc.vec.Vec Hash32)
    (i : Usize) (hi : i.val ≤ v.val.length)
    (hcap : hs.val.length + ((v.val.drop i.val).flatMap (·.val)).length ≤ Usize.max) :
    import.known_packages_loop1 v hs i ⦃ o => o.val = hs.val ++ (v.val.drop i.val).flatMap (·.val) ⦄ := by
  unfold import.known_packages_loop1
  dsimp only
  split
  · have hd := List.drop_eq_getElem_cons (l := v.val) (i := i.val) (by scalar_tac)
    rw [hd, List.flatMap_cons, List.length_append] at hcap
    step as ⟨x, hx⟩
    simp only [jam_codec.HashSet.as_slice, bind_ok]
    step with push_hashes_loop_spec hs (alloc.vec.Vec.deref x) 0#usize (by simp)
      (by simp [hx]; omega) as ⟨h2, hh2⟩
    step as ⟨i2, hi2⟩
    step with known_packages_loop1_spec v h2 i2 (by scalar_tac)
      (by simp only [hh2, hi2, List.length_append]; simp [hx] at *; omega) as ⟨o, ho⟩
    rw [ho, hh2, hi2, hd, List.flatMap_cons]
    simp [hx]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show v.val.length ≤ i.val by scalar_tac)]
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

theorem known_packages_loop2_spec (v : alloc.vec.Vec (alloc.vec.Vec jam_accumulate.accumulation.ReadyEntry))
    (hs : alloc.vec.Vec Hash32) (i : Usize) (hi : i.val ≤ v.val.length)
    (hcap : hs.val.length + ((v.val.drop i.val).flatMap
      (fun q => q.val.map (·.report.spec.package_hash))).length ≤ Usize.max) :
    import.known_packages_loop2 v hs i ⦃ o => o.val = hs.val ++ (v.val.drop i.val).flatMap
      (fun q => q.val.map (·.report.spec.package_hash)) ⦄ := by
  unfold import.known_packages_loop2
  dsimp only
  split
  · have hd := List.drop_eq_getElem_cons (l := v.val) (i := i.val) (by scalar_tac)
    rw [hd, List.flatMap_cons, List.length_append] at hcap
    step as ⟨x, hx⟩
    step with push_ready_loop_spec hs (alloc.vec.Vec.deref x) 0#usize (by simp)
      (by simp [hx] at *; omega) as ⟨h2, hh2⟩
    step as ⟨i2, hi2⟩
    step with known_packages_loop2_spec v h2 i2 (by scalar_tac)
      (by simp only [hh2, hi2, List.length_append]; simp [hx] at *; omega) as ⟨o, ho⟩
    rw [ho, hh2, hi2, hd, List.flatMap_cons]
    simp [hx]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show v.val.length ≤ i.val by scalar_tac)]
termination_by v.val.length - i.val
decreasing_by scalar_decr_tac

theorem known_packages_loop3_spec (v : alloc.vec.Vec (Option jam_codec.AvailAssignment))
    (hs : alloc.vec.Vec Hash32) (i : Usize) (hi : i.val ≤ v.val.length)
    (hcap : hs.val.length + ((v.val.drop i.val).filterMap
      (·.map (·.guarantee.report.spec.package_hash))).length ≤ Usize.max) :
    import.known_packages_loop3 v hs i ⦃ o => o.val = hs.val ++ (v.val.drop i.val).filterMap
      (·.map (·.guarantee.report.spec.package_hash)) ⦄ := by
  unfold import.known_packages_loop3
  dsimp only
  split
  · have hd := List.drop_eq_getElem_cons (l := v.val) (i := i.val) (by scalar_tac)
    rw [hd] at hcap
    step as ⟨x, hx⟩
    rcases x with _ | a
    · simp only [bind_ok]
      step as ⟨i2, hi2⟩
      step with known_packages_loop3_spec v hs i2 (by scalar_tac)
        (by rw [hi2]; simp [← hx] at hcap; exact hcap) as ⟨o, ho⟩
      rw [ho, hi2, hd]
      simp [← hx]
    · have hcap' := hcap
      simp [← hx] at hcap'
      have hc : hs.length < Usize.max := by scalar_tac
      step as ⟨h2, hh2⟩
      step as ⟨i2, hi2⟩
      step with known_packages_loop3_spec v h2 i2 (by scalar_tac)
        (by rw [hi2, hh2]; simp; omega) as ⟨o, ho⟩
      rw [ho, hi2, hh2, hd]
      simp [← hx]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show v.val.length ≤ i.val by scalar_tac)]
termination_by v.val.length - i.val
decreasing_by all_goals (have h1 : (1#usize : Usize).val = 1 := rfl; scalar_decr_tac)

theorem known_packages_loop0_spec (s : jam_block.state.State) (hs : alloc.vec.Vec Hash32)
    (i : Usize) (hi : i.val ≤ s.recent_history.val.length)
    (hcap : hs.val.length + ((s.recent_history.val.drop i.val).flatMap
      (fun b => b.reported.val.map (·.key))).length ≤ Usize.max) :
    import.known_packages_loop0 s hs i ⦃ o => o.1 = s.avail ∧ o.2.1 = s.ready ∧
      o.2.2.1 = s.accumulated ∧ o.2.2.2.val = hs.val ++ (s.recent_history.val.drop i.val).flatMap
        (fun b => b.reported.val.map (·.key)) ⦄ := by
  unfold import.known_packages_loop0
  dsimp only
  split
  · have hd := List.drop_eq_getElem_cons (l := s.recent_history.val) (i := i.val) (by scalar_tac)
    rw [hd, List.flatMap_cons, List.length_append] at hcap
    step as ⟨x, hx⟩
    simp only [jam_collections.SortedMap.as_slice, bind_ok]
    step with push_keys_loop_spec hs (alloc.vec.Vec.deref x.reported) 0#usize (by simp)
      (by simp [hx] at *; omega) as ⟨h2, hh2⟩
    step as ⟨i2, hi2⟩
    step with known_packages_loop0_spec s h2 i2 (by scalar_tac)
      (by simp only [hh2, hi2, List.length_append]; simp [hx] at *; omega) as ⟨o, ho1, ho2, ho3, ho⟩
    refine ⟨ho1, ho2, ho3, ?_⟩
    rw [ho, hh2, hi2, hd, List.flatMap_cons]
    simp [hx]
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show s.recent_history.val.length ≤ i.val by scalar_tac)]
termination_by s.recent_history.val.length - i.val
decreasing_by scalar_decr_tac

/-- `known_packages s` is the set of `pkList s`, under `KnownFits`. -/
@[step] theorem known_packages_spec (s : jam_block.state.State) (hk : KnownFits s) :
    import.known_packages s ⦃ r => Bridge.JamCollections.sortedSet Bridge.JamCollections.octets32 r =
      Std.ExtTreeSet.ofList ((pkList s).map Bridge.JamCollections.octets32) ∧ Bridge.JamCollections.SetInv Bridge.JamCollections.octets32 r ⦄ := by
  unfold KnownFits pkList at hk
  simp only [List.length_append] at hk
  unfold import.known_packages
  have z : (0#usize : Usize).val = 0 := rfl
  have n : (alloc.vec.Vec.new Hash32).val = [] := rfl
  step with known_packages_loop0_spec s (alloc.vec.Vec.new _) 0#usize (by simp)
    (by simp only [z, n, List.drop_zero, List.length_nil, Nat.zero_add]; omega)
    as ⟨v, v1, v2, h0, e1, e2, e3, hh0⟩
  subst e1 e2 e3
  simp only [n, List.drop_zero, List.nil_append] at hh0
  step with known_packages_loop1_spec s.accumulated h0 0#usize (by simp)
    (by simp only [z, hh0, List.drop_zero]; omega) as ⟨h1, hh1⟩
  simp only [List.drop_zero] at hh1
  step with known_packages_loop2_spec s.ready h1 0#usize (by simp)
    (by simp only [z, hh1, hh0, List.drop_zero, List.length_append]; omega) as ⟨h2, hh2⟩
  simp only [List.drop_zero] at hh2
  step with known_packages_loop3_spec s.avail h2 0#usize (by simp)
    (by simp only [z, hh2, hh1, hh0, List.drop_zero, List.length_append]; omega) as ⟨h3, hh3⟩
  simp only [List.drop_zero] at hh3
  apply WP.spec_mono (Refines.JamCollections.sortedSet_from_vec_spec _ Bridge.JamCollections.octets32
    Refines.JamCollections.octets32_keyRefines _)
  intro r ⟨hr, hinv⟩
  refine ⟨?_, hinv⟩
  rw [hr]
  simp [hh3, hh2, hh1, hh0, pkList]

/-- **`known_packages` computes jam-lean's `knownPackages`** of the bridged σ: β_H's reported
    packages, ξ, the reports of ω and ρ (`Spec.BlockImport.knownPackages_eq`). -/
theorem pkList_known (s : jam_block.state.State) :
    Std.ExtTreeSet.ofList ((pkList s).map Bridge.JamCollections.octets32) =
      JAM.knownPackages (Bridge.Block.stateOf s).recent.history (Bridge.Block.stateOf s).accumulated
        ((Bridge.Block.stateOf s).ready.flatten.map (·.1)) (Bridge.Block.stateOf s).avail := by
  rw [Spec.BlockImport.knownPackages_eq]
  apply Std.ExtTreeSet.ext_mem
  intro k
  simp [Std.ExtTreeSet.mem_ofList, pkList, Bridge.Block.stateOf, recentBlock,
    Bridge.JamCollections.sortedMap, Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_ofList, hashSet,
    Std.ExtTreeSet.mem_toList, Bridge.Acc.readyEntryOf, Bridge.availAssignments, workReport,
    availabilitySpec, availAssignment, guarantee, Bridge.JamCollections.entry, hashList_eq_octets32,
    Bridge.JamCollections.octets32]
  constructor
  · rintro (h | ⟨a, ⟨b, hb, ha⟩, rfl⟩ | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨b, hb, a, ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | ⟨b, hb, a, ha, rfl⟩ | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ⟨b, hb, ha⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- `known_packages s`, bridged, is jam-lean's `knownPackages` of `stateOf s`, under `KnownFits`. -/
theorem known_packages_known (s : jam_block.state.State) (hk : KnownFits s) :
    import.known_packages s ⦃ r => Bridge.JamCollections.sortedSet Bridge.JamCollections.octets32 r =
      JAM.knownPackages (Bridge.Block.stateOf s).recent.history (Bridge.Block.stateOf s).accumulated
        ((Bridge.Block.stateOf s).ready.flatten.map (·.1)) (Bridge.Block.stateOf s).avail ∧
      Bridge.JamCollections.SetInv Bridge.JamCollections.octets32 r ⦄ :=
  WP.spec_mono (known_packages_spec s hk) fun _ ⟨h1, h2⟩ => ⟨h1.trans (pkList_known s), h2⟩

end Refines.JamBlock.Import
