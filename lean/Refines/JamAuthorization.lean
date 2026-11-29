import Generated.JamAuthorization.Funs
import Spec.JamAuthorization
import Bridge.JamAuthorization

/-! # The Rust authorization transition refines jam-lean's (GP v0.8.1 §8)

The proofs use jam-lean only through the characterisation lemmas of
`Spec/JamAuthorization.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAuthorization

open jam_authorization Bridge

theorem hash_eq_loop_spec (a b : Std.Array U8 32#usize) (i : Usize) (hi : i.val ≤ 32)
    (hpre : ∀ j (hj : j < i.val), a.val[j]'(by scalar_tac) = b.val[j]'(by scalar_tac)) :
    hash_eq_loop a b i ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold hash_eq_loop
  split
  · step*
  · simp only [WP.spec_ok, true_iff]
    have hi' : i.val = 32 := by scalar_tac
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj _
    exact hpre j (by simp at hj; omega)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

/-- Hash equality, octet by octet. -/
theorem hash_eq_spec (a b : Std.Array U8 32#usize) :
    jam_authorization.hash_eq a b ⦃ r => r = (hashList a == hashList b) ⦄ := by
  unfold jam_authorization.hash_eq
  have := hash_eq_loop_spec a b 0#usize (by simp) (fun j hj => by simp at hj)
  apply WP.spec_mono this
  intro r hr
  rw [Bool.eq_iff_iff, hr, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, fun h => hashList_injective h⟩

theorem hashes_drop_cons (xs : List (Std.Array U8 32#usize)) (i : Nat) (h : i < xs.length) :
    hashes (xs.drop i) = hashList xs[i] :: hashes (xs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-- Loop of `seq_minus_left`: from index `i`, the loop appends the rest of `xs` if the element has
    already been removed, and the rest less its left-most `v` otherwise. -/
theorem seq_minus_left_loop_spec (xs : Slice (Std.Array U8 32#usize)) (v : Std.Array U8 32#usize)
    (out : alloc.vec.Vec (Std.Array U8 32#usize)) (found : Bool) (i : Usize)
    (hout : out.length + (xs.length - i.val) ≤ Usize.max) :
    seq_minus_left_loop xs v out found i ⦃ out' =>
      hashes out'.val = hashes out.val ++
        (if found then hashes (xs.val.drop i.val)
         else JAM.seqMinusLeft (hashes (xs.val.drop i.val)) (hashList v)) ⦄ := by
  unfold seq_minus_left_loop
  simp only
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨a, ha⟩
      step with hash_eq_spec a v as ⟨b, hb⟩
      split
      · rename_i hbt
        step*
        rw [hashes_drop_cons _ _ hi, Spec.Authorization.seqMinusLeft_cons, ← ha, ← hb, hbt]
        simp [out'_post, i2_post]
      · rename_i hbf
        step*
        · simp [x_post]; scalar_tac
        · rw [hashes_drop_cons _ _ hi, Spec.Authorization.seqMinusLeft_cons, ← ha, ← hb]
          rw [out'_post, i2_post, x_post]
          simp [hbf, hashes]
    · simp only [↓reduceIte]
      step*
      · simp [x_post]; scalar_tac
      · rw [hashes_drop_cons _ _ hi]
        simp_all [hashes]
  · have : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, hashes, Spec.Authorization.seqMinusLeft_nil]
termination_by xs.length - i.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- $\mathbf{s} \ominus \{v\}$: the Rust `seq_minus_left xs v` is jam-lean's `seqMinusLeft`. -/
theorem seq_minus_left_spec (xs : Slice (Std.Array U8 32#usize)) (v : Std.Array U8 32#usize) :
    seq_minus_left xs v ⦃ out =>
      hashes out.val = JAM.seqMinusLeft (hashes xs.val) (hashList v) ⦄ := by
  unfold seq_minus_left
  have := seq_minus_left_loop_spec xs v (alloc.vec.Vec.new _) false 0#usize (by simp)
  simpa [hashes] using this

/-- First loop of `pool_used`: copies `pool` from index `j` onto `p`. -/
theorem pool_used_loop0_spec (pool : Slice (Std.Array U8 32#usize))
    (p : alloc.vec.Vec (Std.Array U8 32#usize)) (j : Usize)
    (hp : p.length + (pool.length - j.val) ≤ Usize.max) :
    pool_used_loop0 pool p j ⦃ p' => hashes p'.val = hashes p.val ++ hashes (pool.val.drop j.val) ⦄ := by
  unfold pool_used_loop0
  simp only
  split
  · step*
    simp [p1_post]; scalar_tac
    rw [p'_post, p1_post, j1_post, hashes_drop_cons pool.val j.val (by scalar_tac), a_post]
    simp [hashes]
  · simp [List.drop_eq_nil_of_le (show pool.val.length ≤ j.val by scalar_tac), hashes]
termination_by pool.length - j.val
decreasing_by first | (simp_all; done) | (simp_all; scalar_tac)

/-- One step of $F(c)$: remove the authorizer of a guarantee on core $c$. -/
abbrev usedStep (c : Nat) (p : List (List UInt8)) (u : Nat × List UInt8) : List (List UInt8) :=
  if u.1 = c then JAM.seqMinusLeft p u.2 else p

/-- Second loop of `pool_used`: from guarantee `i` on, removes each authorizer of core `c`. -/
theorem pool_used_loop1_spec (c : Usize) (used : Slice UsedAuth)
    (p : alloc.vec.Vec (Std.Array U8 32#usize)) (i : Usize) :
    pool_used_loop1 c used p i ⦃ p' =>
      hashes p'.val = ((used.val.drop i.val).map usedAuth).foldl (usedStep c.val) (hashes p.val) ⦄ := by
  unfold pool_used_loop1
  simp only
  split
  · have hi : i.val < used.val.length := by scalar_tac
    step as ⟨ua, hua⟩
    step as ⟨i2, hi2⟩
    split
    · rename_i hc
      step with seq_minus_left_spec (alloc.vec.Vec.deref p) ua.authorizer as ⟨p1, hp1⟩
      step*
      rw [p'_post, List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons, hp1, ← hua, i3_post]
      have : ua.core.val = c.val := by
        have := congrArg UScalar.val hc; simp_all
      simp [usedStep, usedAuth, this, alloc.vec.Vec.deref]
    · rename_i hc
      step*
      rw [p'_post, List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons, ← hua, i3_post]
      have : ua.core.val ≠ c.val := by
        intro h; apply hc; apply UScalar.eq_of_val_eq; simp_all
      simp [usedStep, usedAuth, this]
  · simp [List.drop_eq_nil_of_le (show used.val.length ≤ i.val by scalar_tac)]
termination_by used.length - i.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- $F(c)$ (GP §8): the Rust `pool_used pool c used` is jam-lean's `poolUsed`. -/
theorem pool_used_spec (pool : Slice (Std.Array U8 32#usize)) (c : Usize) (used : Slice UsedAuth) :
    pool_used pool c used ⦃ p =>
      hashes p.val = JAM.poolUsed (hashes pool.val) c.val (used.val.map usedAuth) ⦄ := by
  unfold pool_used
  step with pool_used_loop0_spec pool (alloc.vec.Vec.new _) 0#usize (by simp) as ⟨p, hp⟩
  step with pool_used_loop1_spec c used p 0#usize as ⟨p', hp'⟩
  rw [hp', Spec.Authorization.poolUsed_eq, hp]
  simp [hashes]

/-- Loop of `keep_last`: copies `p` from index `i` onto `out`. -/
theorem keep_last_loop_spec (p : Slice (Std.Array U8 32#usize))
    (out : alloc.vec.Vec (Std.Array U8 32#usize)) (i : Usize)
    (hout : out.length + (p.length - i.val) ≤ Usize.max) :
    keep_last_loop p out i ⦃ out' => hashes out'.val = hashes out.val ++ hashes (p.val.drop i.val) ⦄ := by
  unfold keep_last_loop
  simp only
  split
  · step*
    simp [out1_post]; scalar_tac
    rw [out'_post, out1_post, i2_post, hashes_drop_cons p.val i.val (by scalar_tac), a_post]
    simp [hashes]
  · simp [List.drop_eq_nil_of_le (show p.val.length ≤ i.val by scalar_tac), hashes]
termination_by p.length - i.val
decreasing_by first | (simp_all; done) | (simp_all; scalar_tac)

/-- `keep_last p next n`: the last `n` elements of `p` followed by `next` if present. -/
theorem keep_last_spec (p : Slice (Std.Array U8 32#usize)) (next : Option (Std.Array U8 32#usize))
    (n : Usize) :
    keep_last p next n ⦃ out =>
      hashes out.val = (hashes p.val ++ hashes next.toList).drop
        ((hashes p.val ++ hashes next.toList).length - n.val) ⦄ := by
  unfold keep_last
  split
  · rename_i hn
    have : n.val = 0 := by simp_all
    simp [this, hashes]
  · rename_i hn
    have hn' : n.val ≠ 0 := fun h => hn (UScalar.eq_of_val_eq (by simp [h]))
    cases next with
    | none =>
      simp only
      step*
      split
      · rename_i hgt
        step as ⟨i1, hi1⟩
        step with keep_last_loop_spec p (alloc.vec.Vec.new _) i1 (by simp; scalar_tac) as ⟨out, hout⟩
        have hi1' : i1.val = p.val.length - n.val := by scalar_tac
        simp only [hashes] at hout ⊢
        simp [hout, hi1', List.map_drop]
      · rename_i hle
        step with keep_last_loop_spec p (alloc.vec.Vec.new _) 0#usize (by simp) as ⟨out, hout⟩
        have : p.val.length - n.val = 0 := by scalar_tac
        simp only [hashes] at hout ⊢
        simp [hout, this]
    | some h =>
      simp only
      step as ⟨room, hroom, hroom1⟩
      split
      · rename_i hgt
        step as ⟨i1, hi1⟩
        step with keep_last_loop_spec p (alloc.vec.Vec.new _) i1 (by simp; scalar_tac) as ⟨out, hout⟩
        step as ⟨out1, hout1⟩
        · simp [hashes] at hout
          have := congrArg List.length hout
          simp at this; scalar_tac
        · have hle : p.val.length + 1 - n.val ≤ (p.val.map hashList).length := by simp; scalar_tac
          have hi1' : i1.val = p.val.length + 1 - n.val := by scalar_tac
          simp only [hashes] at hout ⊢
          rw [hout1, List.map_append, hout]
          simp [hi1', List.map_drop, List.drop_append_of_le_length hle]
      · rename_i hle
        step with keep_last_loop_spec p (alloc.vec.Vec.new _) 0#usize (by simp) as ⟨out, hout⟩
        step as ⟨out1, hout1⟩
        · simp [hashes] at hout
          have := congrArg List.length hout
          simp at this; scalar_tac
        · have : p.val.length + 1 - n.val = 0 := by scalar_tac
          simp only [hashes] at hout ⊢
          simp [hout1, hout, this]

/-- A `u32` read as a `usize` keeps its value. -/
theorem cast_u32_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.Usize_numBits_eq, h] <;> scalar_tac

/-- $\alpha'[c]$ (GP §8): with `pool_size` = $\mathsf{O}$, the Rust
    `pool_next pool_size pool queue c slot used` is jam-lean's `poolNext`. -/
theorem pool_next_spec (params : JAM.Params) (poolSize : Usize) (pool queue : Slice (Std.Array U8 32#usize))
    (c : Usize) (slot : U32) (used : Slice UsedAuth) (hp : params.authPoolSize = poolSize.val) :
    pool_next poolSize pool queue c slot used ⦃ out =>
      hashes out.val = JAM.poolNext params (hashes pool.val) (hashes queue.val) c.val slot.val
        (used.val.map usedAuth) ⦄ := by
  unfold pool_next
  step with pool_used_spec pool c used as ⟨p, hp'⟩
  step as ⟨b, hb⟩
  rw [Spec.Authorization.poolNext_eq, ← hp', hp]
  split
  · rename_i hbt
    have hq : queue.val = [] := by
      have : queue.length = 0 := by rw [← hb]; exact hbt
      simpa using this
    step with keep_last_spec p.deref none poolSize as ⟨out, hout⟩
    rw [hout]
    simp [hq, hashes, alloc.vec.Vec.deref]
  · rename_i hbf
    have hq : queue.val.length ≠ 0 := by
      intro h; apply hbf; rw [hb]; simpa using h
    step as ⟨i, hi⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, ha⟩
    step with keep_last_spec p.deref (some a) poolSize as ⟨out, hout⟩
    rw [hout]
    have hidx : i2.val = slot.val % queue.val.length := by
      rw [hi2, hi, cast_u32_usize_val]; simp
    have hne : (hashes queue.val).isEmpty = false := by
      simp [hashes]; intro h; simp [h] at hq
    have hget : (hashes queue.val).getD (slot.val % (hashes queue.val).length) [] = hashList a := by
      simp only [hashes, List.length_map, ← hidx, ha]
      rw [List.getD_eq_getElem _ _ (by simp; scalar_tac)]
      simp
    simp only [hne, hget]
    simp [hashes, alloc.vec.Vec.deref]

/-- Reading core `c`'s pool or queue: an empty one past the end, as jam-lean's `getD c []`. -/
theorem select_spec (v : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (c : Usize) :
    (if c < v.len then do
        let x ← Slice.index_usize v c
        ok (alloc.vec.Vec.deref x)
      else ok (Array.to_slice (Std.Array.empty (Std.Array U8 32#usize)))) ⦃ s =>
      hashes s.val = (pools v.val).getD c.val [] ⦄ := by
  split
  · step*
    have hc : c.val < v.val.length := by scalar_tac
    rw [List.getD_eq_getElem _ _ (by simp [pools]; exact hc)]
    simp_all [pools, alloc.vec.Vec.deref]
  · have hc : v.val.length ≤ c.val := by scalar_tac
    rw [List.getD_eq_default _ _ (by simp [pools]; exact hc)]
    simp [hashes, Array.to_slice, Std.Array.empty]

/-- The core loop of `authorizations`: from core `c`, appends `poolNext` of each core below
    `core_count`. -/
theorem authorizations_loop_spec (params : JAM.Params) (coreCount poolSize : Usize)
    (ps qs : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (slot : U32) (used : Slice UsedAuth)
    (out : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 32#usize))) (c : Usize)
    (hp : params.authPoolSize = poolSize.val)
    (hout : out.length + (coreCount.val - c.val) ≤ Usize.max) :
    authorizations_loop coreCount poolSize ps qs slot used out c ⦃ out' =>
      pools out'.val = pools out.val ++ (List.range' c.val (coreCount.val - c.val)).map fun k =>
        JAM.poolNext params ((pools ps.val).getD k []) ((pools qs.val).getD k []) k slot.val
          (used.val.map usedAuth) ⦄ := by
  unfold authorizations_loop
  split
  · step with select_spec ps c as ⟨pool, hpool⟩
    step with select_spec qs c as ⟨queue, hqueue⟩
    step with pool_next_spec params poolSize pool queue c slot used hp as ⟨v, hv⟩
    step*
    simp [out1_post]; scalar_tac
    rw [out'_post, out1_post, c1_post, show coreCount.val - c.val = (coreCount.val - (c.val + 1)) + 1 by scalar_tac,
      List.range'_succ]
    simp [pools, hv, hpool, hqueue]
  · have : coreCount.val - c.val = 0 := by scalar_tac
    simp [this]
termination_by coreCount.val - c.val
decreasing_by first | (simp_all; done) | (simp_all; scalar_tac)

/-- The authorization transition $\alpha \mapsto \alpha'$ (GP §8): with `core_count` = $\mathsf{C}$ and
    `pool_size` = $\mathsf{O}$, the Rust `authorizations` is jam-lean's `JAM.authorizations` on the
    bridged pools, queues and guarantees. No other hypotheses: it never panics. -/
theorem authorizations_spec (params : JAM.Params) (coreCount poolSize : Usize)
    (ps qs : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (slot : U32) (used : Slice UsedAuth)
    (hc : params.coreCount = coreCount.val) (hp : params.authPoolSize = poolSize.val) :
    authorizations coreCount poolSize ps qs slot used ⦃ out =>
      pools out.val = JAM.authorizations params (pools ps.val) (pools qs.val) slot.val
        (used.val.map usedAuth) ⦄ := by
  unfold authorizations
  have := authorizations_loop_spec params coreCount poolSize ps qs slot used
    (alloc.vec.Vec.new _) 0#usize hp (by simp; scalar_tac)
  rw [Spec.Authorization.authorizations_eq, hc, List.range_eq_range']
  simpa [pools] using this

/-- The parameter hypotheses of `authorizations_spec` are satisfiable: at jam-lean's tiny chain
    ($\mathsf{C} = 2$, $\mathsf{O} = 8$) the theorem applies with `core_count = 2`, `pool_size = 8`. -/
theorem authorizations_tiny (ps qs : Slice (alloc.vec.Vec (Std.Array U8 32#usize))) (slot : U32)
    (used : Slice UsedAuth) :
    authorizations 2#usize 8#usize ps qs slot used ⦃ out =>
      pools out.val = JAM.authorizations JAM.Params.tiny (pools ps.val) (pools qs.val) slot.val
        (used.val.map usedAuth) ⦄ :=
  authorizations_spec JAM.Params.tiny 2#usize 8#usize ps qs slot used rfl rfl

end Refines.JamAuthorization
