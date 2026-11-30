import Generated.JamStatistics.Funs
import Spec.JamStatistics
import Bridge.JamStatistics

/-! # The Rust statistics refine jam-lean's (GP v0.8.1 §13)

The proofs use jam-lean only through the characterisation lemmas of `Spec/JamStatistics.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamStatistics

open jam_statistics Bridge

/-- The result of a checked sum: `some z` with `z` = the sum when it is below $2^{64}$, else `none`. -/
def Sum64 (o : Option U64) (n : Nat) : Prop :=
  match o with
  | some z => z.val = n
  | none => 2 ^ 64 ≤ n

theorem add_spec (x y : U64) : jam_statistics.add x y ⦃ o => Sum64 o (x.val + y.val) ⦄ := by
  unfold jam_statistics.add
  have := U64.checked_add_bv_spec x y
  simp only [WP.spec_ok]
  split at this <;> rename_i h <;> simp only [Sum64, h] <;> simp_all [U64.max, U64.numBits] <;> omega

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

theorem hash_eq_spec (a b : Std.Array U8 32#usize) :
    jam_statistics.hash_eq a b ⦃ r => r = (hashList a == hashList b) ⦄ := by
  unfold jam_statistics.hash_eq
  have := hash_eq_loop_spec a b 0#usize (by simp) (fun j hj => by simp at hj)
  apply WP.spec_mono this
  intro r hr
  rw [Bool.eq_iff_iff, hr, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, fun h => hashList_injective h⟩

theorem contains_hash_loop_spec (s : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize)
    (i : Usize) :
    contains_hash_loop s h i ⦃ r => r = ((s.val.drop i.val).map hashList).contains (hashList h) ⦄ := by
  unfold contains_hash_loop
  simp only
  split
  · have hi : i.val < s.val.length := by scalar_tac
    step as ⟨a, ha⟩
    step with hash_eq_spec a h as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons hi]
    split
    · rename_i hbt
      simp only [WP.spec_ok, List.map_cons, List.contains_cons, ← ha]
      rw [hbt] at hb
      have : hashList a = hashList h := by simpa using hb.symm
      simp [this]
    · rename_i hbf
      step*
      rw [r_post]
      have : hashList a ≠ hashList h := by intro e; simp [e] at hb; simp_all
      simp only [List.map_cons, List.contains_cons, ← ha, i2_post]
      simp [Ne.symm this]
  · have : s.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by s.length - i.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- Membership of a hash in a slice. -/
theorem contains_hash_spec (s : Slice (Std.Array U8 32#usize)) (h : Std.Array U8 32#usize) :
    contains_hash s h ⦃ r => r = (s.val.map hashList).contains (hashList h) ⦄ := by
  unfold contains_hash
  simpa using contains_hash_loop_spec s h 0#usize

/-- A `u16` read as a `usize` keeps its value. -/
theorem cast_u16_usize_val (x : U16) : (UScalar.cast .Usize x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.Usize_numBits_eq, h] <;> scalar_tac

theorem assured_by_loop_spec (assurers : Slice U16) (v : Usize) (i : Usize) :
    assured_by_loop assurers v i ⦃ r =>
      r = ((assurers.val.drop i.val).map (·.val)).contains v.val ⦄ := by
  unfold assured_by_loop
  simp only
  split
  · have hi : i.val < assurers.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [List.drop_eq_getElem_cons hi]
    split
    · rename_i he
      have : x.val = v.val := by rw [← he, hy, cast_u16_usize_val]
      simp only [WP.spec_ok, List.map_cons, List.contains_cons, ← hx]
      simp [this]
    · rename_i he
      step*
      rw [r_post, i4_post]
      have : x.val ≠ v.val := fun h => he (UScalar.eq_of_val_eq (by rw [hy, cast_u16_usize_val, h]))
      simp only [List.map_cons, List.contains_cons, ← hx]
      simp [Ne.symm this]
  · have : assurers.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by assurers.length - i.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- Whether an assurance is by validator `v`. -/
theorem assured_by_spec (assurers : Slice U16) (v : Usize) :
    assured_by assurers v ⦃ r => r = (assurers.val.map (·.val)).contains v.val ⦄ := by
  unfold assured_by
  simpa using assured_by_loop_spec assurers v 0#usize

/-- A `usize` read as a `u64` keeps its value. -/
theorem cast_usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.U64_numBits_eq] <;> rw [UScalarTy.Usize_numBits_eq, h] at this <;> omega

/-- The octet counts of a preimages extrinsic. -/
abbrev blobLens (ps : List jam_codec.Preimage) : List Nat := ps.map fun p => p.blob.length

theorem preimages_size_loop_spec (ps : Slice jam_codec.Preimage) (s : U64) (i : Usize) :
    preimages_size_loop ps s i ⦃ o => Sum64 o (s.val + (blobLens (ps.val.drop i.val)).sum) ⦄ := by
  unfold preimages_size_loop
  simp only
  split
  · have hi : i.val < ps.val.length := by scalar_tac
    step as ⟨p, hp⟩
    step as ⟨n, hn⟩
    step with add_spec s n as ⟨o, ho⟩
    rw [List.drop_eq_getElem_cons hi]
    rw [hn, cast_usize_u64_val] at ho
    subst hp
    simp only [alloc.vec.Vec.len_val] at ho
    cases o with
    | none =>
      simp only [WP.spec_ok, Sum64, List.map_cons, List.sum_cons] at ho ⊢
      omega
    | some x =>
      simp only [Sum64] at ho
      simp only
      step*
      rw [i4_post, ho] at o_post
      simp only [blobLens, List.map_cons, List.sum_cons] at o_post ⊢
      rwa [Nat.add_assoc] at o_post
  · have : ps.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, Sum64]
termination_by ps.length - i.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- $\sum_{\mathbf{p} \in \mathbf{E}_P} |\mathbf{p}_d|$, checked. -/
theorem preimages_size_spec (ps : Slice jam_codec.Preimage) :
    preimages_size ps ⦃ o => Sum64 o (blobLens ps.val).sum ⦄ := by
  unfold preimages_size
  simpa using preimages_size_loop_spec ps 0#u64 0#usize

/-- Same epoch: $\lfloor a/e \rfloor = \lfloor b/e \rfloor$ on naturals (division by 0 gives 0). -/
theorem same_epoch_spec (e a b : U32) :
    same_epoch e a b ⦃ r => r = decide (a.val / e.val = b.val / e.val) ⦄ := by
  unfold same_epoch
  split
  · rename_i h
    have : e.val = 0 := by simp [h]
    simp [this]
  · step*

/-- The result of a checked record computation: `some x` with `x` bridging to jam-lean's record,
    or `none` when jam-lean's record has a field of $2^{64}$ or more. -/
def VRes (o : Option ValidatorRecord) (j : JAM.ValidatorRecord) : Prop :=
  match o with
  | some x => vrec x = j
  | none => ¬ VFits j

/-- The same for a list of records. -/
def VResL (o : Option (alloc.vec.Vec ValidatorRecord)) (j : List JAM.ValidatorRecord) : Prop :=
  match o with
  | some x => x.val.map vrec = j
  | none => ¬ ∀ r ∈ j, VFits r

/-- $\pi_V^\dagger[v]$. -/
theorem dagger_one_spec (r : ValidatorRecord) (v : Usize) (assurers : Slice U16) :
    dagger_one r v assurers ⦃ o =>
      VRes o (Spec.Statistics.daggerOne (assurers.val.map (·.val)) v.val (vrec r)) ⦄ := by
  unfold dagger_one
  step with assured_by_spec assurers v as ⟨b, hb⟩
  have key : ∀ a : U64, a.val = (if (assurers.val.map (·.val)).contains v.val then 1 else 0) →
      (do let o ← jam_statistics.add r.assurances a
          match o with
          | none => ok none
          | some x => ok (some { r with assurances := x })) ⦃ o =>
        VRes o (Spec.Statistics.daggerOne (assurers.val.map (·.val)) v.val (vrec r)) ⦄ := by
    intro a ha'
    step with add_spec r.assurances a as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [Sum64] at ho
      simp only [WP.spec_ok, VRes, VFits, Spec.Statistics.daggerOne, vrec]
      rw [← ha']; omega
    | some x =>
      simp only [Sum64] at ho
      simp only [WP.spec_ok, VRes, Spec.Statistics.daggerOne, vrec]
      rw [ho, ha']
  split
  · rename_i hbt
    step*
    exact key 1#u64 (by rw [← hb, hbt]; rfl)
  · rename_i hbf
    step*
    exact key 0#u64 (by rw [← hb]; simp at hbf; simp [hbf])

/-- $\pi_V^\dagger$ from index `s` on. -/
def dag (a : List Nat) : Nat → List JAM.ValidatorRecord → List JAM.ValidatorRecord
  | _, [] => []
  | s, r :: rs => Spec.Statistics.daggerOne a s r :: dag a (s + 1) rs

theorem mapIdx_dag (a : List Nat) (l : List JAM.ValidatorRecord) (s : Nat) :
    l.mapIdx (fun v r => Spec.Statistics.daggerOne a (v + s) r) = dag a s l := by
  induction l generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.mapIdx_cons, dag, Nat.zero_add]
    congr 1
    rw [← ih (s + 1)]
    congr 1; funext v r; congr 1; omega

theorem dag_fits_cons (a : List Nat) (s : Nat) (r : JAM.ValidatorRecord) (rs : List JAM.ValidatorRecord) :
    (∀ x ∈ dag a s (r :: rs), VFits x) ↔
      VFits (Spec.Statistics.daggerOne a s r) ∧ ∀ x ∈ dag a (s + 1) rs, VFits x := by
  simp [dag]

theorem dagger_all_loop_spec (curr : Slice ValidatorRecord) (assurers : Slice U16)
    (out : alloc.vec.Vec ValidatorRecord) (v : Usize)
    (hout : out.length + (curr.length - v.val) ≤ Usize.max) :
    dagger_all_loop curr assurers out v ⦃ o =>
      VResL o (out.val.map vrec ++
        dag (assurers.val.map (·.val)) v.val ((curr.val.drop v.val).map vrec)) ⦄ := by
  unfold dagger_all_loop
  simp only
  split
  · have hv : v.val < curr.val.length := by scalar_tac
    step as ⟨r, hr⟩
    subst hr
    step with dagger_one_spec _ v assurers as ⟨o, ho⟩
    rw [List.drop_eq_getElem_cons hv, List.map_cons, dag]
    cases o with
    | none =>
      simp only [VRes] at ho
      simp only [WP.spec_ok, VResL, List.mem_append, List.mem_cons]
      intro h; exact ho (h _ (Or.inr (Or.inl rfl)))
    | some x =>
      simp only [VRes] at ho
      simp only
      step*
      · simp [out1_post]; scalar_tac
      · rw [v1_post] at o_post
        revert o_post
        cases o <;> simp only [VResL] <;> intro h
        · intro hall; apply h; intro y hy
          simp only [List.mem_append, List.mem_map] at hy
          rcases hy with ⟨z, hz, rfl⟩ | hy
          · simp only [out1_post, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact hall _ (List.mem_append_left _ (List.mem_map_of_mem hz))
            · exact vFits_vrec _
          · exact hall _ (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
        · rw [h, out1_post, ← ho]; simp
  · have : curr.val.length ≤ v.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, VResL, dag]
termination_by curr.length - v.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- $\pi_V^\dagger$ for every validator. -/
theorem dagger_all_spec (curr : Slice ValidatorRecord) (assurers : Slice U16) :
    dagger_all curr assurers ⦃ o =>
      VResL o ((curr.val.map vrec).mapIdx fun v r =>
        Spec.Statistics.daggerOne (assurers.val.map (·.val)) v r) ⦄ := by
  unfold dagger_all
  have := dagger_all_loop_spec curr assurers (alloc.vec.Vec.new _) 0#usize (by simp)
  have h0 := mapIdx_dag (assurers.val.map (·.val)) (curr.val.map vrec) 0
  simp only [Nat.add_zero] at h0
  rw [h0]
  simpa using this

/-- How the Rust arguments of `credit` and `validator_stats` stand for jam-lean's input `i`. -/
structure InputRel (i : JAM.ValidatorStatsInput) (author : U16) (tc : U64) (pre : Slice jam_codec.Preimage)
    (act : Slice (Std.Array U8 32#usize)) (reps : Slice (Std.Array U8 32#usize)) : Prop where
  author : i.author = author.val
  tickets : i.ticketCount = tc.val
  preimages : i.preimages = pre.val.map preimage
  activeEd : i.activeEd = act.val.map hashList
  reporters : ∀ x, i.reporters.contains x = (reps.val.map hashList).contains x

theorem preimage_lens (pre : Slice jam_codec.Preimage) :
    ((pre.val.map preimage).map (·.2.length)).sum = (blobLens pre.val).sum := by
  simp [preimage, bytes, Function.comp_def]

/-- The guarantee credit alone (the non-author case and the author case's tail). -/
theorem credit_guarantee (r : ValidatorRecord) (v : Usize) (act reps : Slice (Std.Array U8 32#usize))
    (j : JAM.ValidatorRecord) (hv : v.val < act.length)
    (hj : j.guarantees = r.guarantees.val)
    (rest : ValidatorRecord → ValidatorRecord) (hrest : ∀ x : U64, vrec (rest { r with guarantees := x }) =
      { j with guarantees := x.val })
    (hrest0 : vrec (rest r) = j) (i : JAM.ValidatorStatsInput)
    (hi : i.reporters.contains (i.activeEd.getD v.val []) = (reps.val.map hashList).contains (hashList (act.val[v.val]'(by scalar_tac)))) :
    (do
      let a ← Slice.index_usize act v
      let b ← contains_hash reps a
      if b then
        let o ← jam_statistics.add r.guarantees 1#u64
        match o with
        | none => ok none
        | some x => ok (some (rest { r with guarantees := x }))
      else ok (some (rest r))) ⦃ o =>
      VRes o { j with guarantees := j.guarantees +
        if i.reporters.contains (i.activeEd.getD v.val []) then 1 else 0 } ⦄ := by
  step as ⟨a, ha⟩
  subst ha
  step with contains_hash_spec reps _ as ⟨b, hb⟩
  rw [hi, ← hb]
  split
  · rename_i hbt
    step with add_spec r.guarantees 1#u64 as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [Sum64] at ho
      simp only [WP.spec_ok, VRes, VFits]
      simp [hbt]; omega
    | some x =>
      simp only [Sum64] at ho
      simp only [WP.spec_ok, VRes, hrest]
      simp [hbt, ho, hj]
  · rename_i hbf
    simp only [WP.spec_ok, VRes, hrest0]
    simp at hbf; simp [hbf]

/-- $\pi'_V[v]$ from its $\pi_V^\ddagger$ entry (GP §13.1). -/
theorem credit_spec (r : ValidatorRecord) (v : Usize) (author : U16) (tc : U64)
    (pre : Slice jam_codec.Preimage) (act reps : Slice (Std.Array U8 32#usize)) (i : JAM.ValidatorStatsInput)
    (hrel : InputRel i author tc pre act reps) (hv : v.val < act.length) :
    credit r v author tc pre act reps ⦃ o => VRes o (Spec.Statistics.creditOne i v.val (vrec r)) ⦄ := by
  have hi : i.reporters.contains (i.activeEd.getD v.val []) =
      (reps.val.map hashList).contains (hashList (act.val[v.val]'(by scalar_tac))) := by
    rw [hrel.reporters, hrel.activeEd, List.getD_eq_getElem _ _ (by simp; scalar_tac)]
    simp
  unfold credit
  step as ⟨k, hk⟩
  have hk' : k.val = author.val := by rw [hk, cast_u16_usize_val]
  split
  · rename_i hva
    have hva' : v.val = i.author := by rw [hrel.author, ← hk', hva]
    step with add_spec r.blocks 1#u64 as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [Sum64] at ho
      simp only [WP.spec_ok, VRes, VFits, Spec.Statistics.creditOne, vrec, hva', if_true]
      simp at ho; omega
    | some x =>
    simp only [Sum64] at ho
    simp only
    step with add_spec r.tickets tc as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only [Sum64] at ho1
      simp only [WP.spec_ok, VRes, VFits, Spec.Statistics.creditOne, vrec, hva', if_true, hrel.tickets]
      omega
    | some x1 =>
    simp only [Sum64] at ho1
    simp only
    step as ⟨n, hn⟩
    step with add_spec r.preimages _ as ⟨o2, ho2⟩
    have hn' : n.val = i.preimages.length := by
      rw [hn, cast_usize_u64_val, hrel.preimages]; simp
    cases o2 with
    | none =>
      simp only [Sum64, hn'] at ho2
      simp only [WP.spec_ok, VRes, VFits, Spec.Statistics.creditOne, vrec, hva', if_true]
      omega
    | some x2 =>
    simp only [Sum64, hn'] at ho2
    simp only
    step with preimages_size_spec pre as ⟨o3, ho3⟩
    have hsz : (i.preimages.map (·.2.length)).sum = (blobLens pre.val).sum := by
      rw [hrel.preimages, preimage_lens]
    cases o3 with
    | none =>
      simp only [Sum64] at ho3
      simp only [WP.spec_ok, VRes, VFits, Spec.Statistics.creditOne, vrec, hva', if_true, hsz]
      omega
    | some x3 =>
    simp only [Sum64] at ho3
    simp only
    step with add_spec r.preimages_size x3 as ⟨o4, ho4⟩
    cases o4 with
    | none =>
      simp only [Sum64] at ho4
      simp only [WP.spec_ok, VRes, VFits, Spec.Statistics.creditOne, vrec, hva', if_true, hsz]
      omega
    | some x4 =>
    simp only [Sum64] at ho4
    simp only
    have := credit_guarantee r v act reps
      { vrec r with blocks := x.val, tickets := x1.val, preimages := x2.val, preimagesSize := x4.val }
      hv rfl (fun q => { q with blocks := x, tickets := x1, preimages := x2, preimages_size := x4 })
      (fun y => rfl) rfl i hi
    convert this using 2
    simp only [Spec.Statistics.creditOne, vrec, hva', if_true, hsz, hrel.tickets]
    rw [ho, ho1, ho2, ho4, ho3]
  · rename_i hva
    have hva' : ¬ v.val = i.author := by
      rw [hrel.author, ← hk']; intro h; exact hva (UScalar.eq_of_val_eq h)
    have := credit_guarantee r v act reps (vrec r) hv rfl (fun q => q) (fun y => rfl) rfl i hi
    convert this using 2
    simp [Spec.Statistics.creditOne, hva']

/-- The result of the validator update: both record lists bridge to jam-lean's, or `none` when
    some record of jam-lean's result has a field of $2^{64}$ or more. -/
def VResP (o : Option (alloc.vec.Vec ValidatorRecord × alloc.vec.Vec ValidatorRecord))
    (j : List JAM.ValidatorRecord × List JAM.ValidatorRecord) : Prop :=
  match o with
  | some (c, l) => c.val.map vrec = j.1 ∧ l.val.map vrec = j.2
  | none => ¬ ∀ r ∈ j.1 ++ j.2, VFits r

/-- jam-lean's $\pi_V^\ddagger[v]$, read from $\pi_V^\dagger$ within an epoch and zero otherwise. -/
def ddag (same : Bool) (a : List Nat) (curr : List JAM.ValidatorRecord) (v : Nat) :
    JAM.ValidatorRecord :=
  if same then ((curr.mapIdx fun v r => Spec.Statistics.daggerOne a v r).getD v {}) else {}

theorem default_vrec : ∀ r, ValidatorRecord.Insts.CoreDefaultDefault.default = ok r → vrec r = {} := by
  intro r h
  simp only [ValidatorRecord.Insts.CoreDefaultDefault.default, ok.injEq] at h
  subst h; rfl

/-- $\pi_V^\ddagger[v]$. -/
theorem ddagger_spec (same : Bool) (curr : Slice ValidatorRecord) (v : Usize) (assurers : Slice U16) :
    ddagger same curr v assurers ⦃ o =>
      VRes o (ddag same (assurers.val.map (·.val)) (curr.val.map vrec) v.val) ⦄ := by
  unfold ddagger
  split
  · rename_i hs
    simp only
    split
    · have hv : v.val < curr.val.length := by scalar_tac
      step as ⟨r, hr⟩
      subst hr
      have := dagger_one_spec (curr.val[v.val]) v assurers
      simp only [ddag, hs, ite_true]
      rw [List.getD_eq_getElem _ _ (by simp; exact hv)]
      simpa using this
    · have hv : curr.val.length ≤ v.val := by scalar_tac
      simp only [ddag, hs, ite_true]
      rw [List.getD_eq_default _ _ (by simp; exact hv)]
      unfold ValidatorRecord.Insts.CoreDefaultDefault.default
      step*
      rfl
  · rename_i hs
    simp only [ddag]
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ite_false]
    unfold ValidatorRecord.Insts.CoreDefaultDefault.default
    step*
    rfl

theorem vFits_of_creditOne (i : JAM.ValidatorStatsInput) (v : Nat) (r : JAM.ValidatorRecord)
    (h : VFits (Spec.Statistics.creditOne i v r)) : VFits r := by
  simp only [VFits, Spec.Statistics.creditOne] at h ⊢
  omega

theorem validator_stats_loop_spec (curr last : Slice ValidatorRecord) (assurers : Slice U16)
    (author : U16) (tc : U64) (pre : Slice jam_codec.Preimage) (act g : Slice (Std.Array U8 32#usize))
    (same : Bool) (next : alloc.vec.Vec ValidatorRecord) (v : Usize) (i : JAM.ValidatorStatsInput)
    (hrel : InputRel i author tc pre act g) (ha : i.assurers = assurers.val.map (·.val))
    (hnext : next.length + (act.length - v.val) ≤ Usize.max) :
    validator_stats_loop curr last assurers author tc pre act g same next v ⦃ o =>
      VResP o (next.val.map vrec ++ (List.range' v.val (act.length - v.val)).map
          (fun k => Spec.Statistics.creditOne i k (ddag same i.assurers (curr.val.map vrec) k)),
        if same then last.val.map vrec
        else (curr.val.map vrec).mapIdx fun v r => Spec.Statistics.daggerOne i.assurers v r) ⦄ := by
  unfold validator_stats_loop
  simp only
  split
  · have hv : v.val < act.val.length := by scalar_tac
    step with ddagger_spec same curr v assurers as ⟨ob, hob⟩
    rw [show act.length - v.val = (act.length - (v.val + 1)) + 1 by scalar_tac, List.range'_succ]
    cases ob with
    | none =>
      simp only [VRes] at hob
      simp only [WP.spec_ok, VResP]
      intro h
      apply hob
      rw [← ha]
      apply vFits_of_creditOne i v.val
      apply h
      simp
    | some b =>
    simp only [VRes] at hob
    simp only
    step with credit_spec b v author tc pre act g i hrel hv as ⟨oc, hoc⟩
    cases oc with
    | none =>
      simp only [VRes] at hoc
      simp only [WP.spec_ok, VResP]
      intro h
      apply hoc
      apply h
      simp [hob, ← ha]
    | some c =>
    simp only [VRes] at hoc
    simp only
    step*
    · simp [next1_post]; scalar_tac
    · rw [v1_post] at o_post
      have hc : vrec c = Spec.Statistics.creditOne i v.val (ddag same i.assurers (curr.val.map vrec) v.val) := by
        rw [hoc, hob, ha]
      have heq : next1.val.map vrec ++ (List.range' (v.val + 1) (act.length - (v.val + 1))).map
            (fun k => Spec.Statistics.creditOne i k (ddag same i.assurers (curr.val.map vrec) k)) =
          next.val.map vrec ++ (v.val :: List.range' (v.val + 1) (act.length - (v.val + 1))).map
            (fun k => Spec.Statistics.creditOne i k (ddag same i.assurers (curr.val.map vrec) k)) := by
        rw [next1_post]; simp [hc]
      rw [heq] at o_post
      exact o_post
  · have hv : act.val.length ≤ v.val := by scalar_tac
    have h0 : act.length - v.val = 0 := by scalar_tac
    rw [h0]
    cases same
    · simp only [Bool.false_eq_true, ite_false]
      step with dagger_all_spec curr assurers as ⟨od, hod⟩
      cases od with
      | none =>
        simp only [VResL] at hod
        simp only [WP.spec_ok, VResP, ha]
        intro h; apply hod; intro r hr; exact h r (by simp [hr])
      | some d =>
        simp only [VResL] at hod
        simp only [WP.spec_ok, VResP, ha]
        simp [hod]
    · simp only [ite_true]
      step*
      · intro x _; rfl
      · subst last_post; simp only [VResP]; exact ⟨by simp, rfl⟩
termination_by act.length - v.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

/-- jam-lean's input to the validator update, read from the Rust arguments. -/
def vInput (priorSlot slot : U32) (assurers : Slice U16) (author : U16) (tc : U64)
    (pre : Slice jam_codec.Preimage) (act : Slice (Std.Array U8 32#usize)) (reporters : jam_codec.HashSet) :
    JAM.ValidatorStatsInput where
  priorSlot := priorSlot.val
  slot := slot.val
  author := author.val
  ticketCount := tc.val
  preimages := pre.val.map preimage
  assurers := assurers.val.map (·.val)
  activeEd := act.val.map hashList
  reporters := hashSet reporters

/-- The validator update $(\pi_V, \pi_L) \mapsto (\pi'_V, \pi'_L)$ (GP §13.1): with `epoch_len` =
    $\mathsf{E}$, the Rust `validator_stats` returns `some (c, l)` with `c`, `l` bridging to jam-lean's
    `validatorStats` on the bridged inputs, or `none` exactly when some record of jam-lean's result
    has a field of $2^{64}$ or more (every bridged record fits, `vFits_vrec`). It never panics. -/
theorem validator_stats_spec (params : JAM.Params) (epochLen : U32) (curr last : Slice ValidatorRecord)
    (priorSlot slot : U32) (assurers : Slice U16) (author : U16) (tc : U64) (pre : Slice jam_codec.Preimage)
    (act : Slice (Std.Array U8 32#usize)) (reporters : jam_codec.HashSet)
    (he : params.epochLen = epochLen.val) :
    validator_stats epochLen curr last priorSlot slot assurers author tc pre act reporters ⦃ o =>
      VResP o (JAM.validatorStats params (curr.val.map vrec) (last.val.map vrec)
        (vInput priorSlot slot assurers author tc pre act reporters)) ⦄ := by
  unfold validator_stats
  unfold jam_codec.HashSet.as_slice
  step*
  step with same_epoch_spec epochLen priorSlot slot as ⟨same, hsame⟩
  have hrel : InputRel (vInput priorSlot slot assurers author tc pre act reporters) author tc pre act
      (alloc.vec.Vec.deref reporters) :=
    { author := rfl, tickets := rfl, preimages := rfl, activeEd := rfl,
      reporters := fun x => by
        simp only [vInput, hashSet, Spec.Statistics.octetSet_contains_ofList, alloc.vec.Vec.deref,
          Slice.from_val] }
  have := validator_stats_loop_spec curr last assurers author tc pre act (alloc.vec.Vec.deref reporters)
    same (alloc.vec.Vec.new _) 0#usize _ hrel rfl (by simp)
  apply WP.spec_mono this
  intro o ho
  rw [Spec.Statistics.validatorStats_eq]
  simp only [vInput] at ho ⊢
  rw [he]
  have hlen : (act.val.map hashList).length = act.length := by simp
  cases same
  · have hne : ¬ priorSlot.val / epochLen.val = slot.val / epochLen.val := by simpa using hsame
    simp only [hne, ite_false]
    rw [hlen, List.range_eq_range']
    convert ho using 2 <;> simp [ddag]
  · have heq : priorSlot.val / epochLen.val = slot.val / epochLen.val := by simpa using hsame
    simp only [heq, ite_true]
    rw [hlen, List.range_eq_range']
    convert ho using 2 <;> simp [ddag]

/-! ## Core statistics $\pi'_C$ (GP §13.2) -/

/-- The sum of a figure over a list. -/
def S {α : Type} (f : α → Nat) (l : List α) : Nat := (l.map f).sum

def fg (d : jam_codec.WorkDigest) : Nat := d.gas_used.val
def fi (d : jam_codec.WorkDigest) : Nat := d.import_count.val
def fx (d : jam_codec.WorkDigest) : Nat := d.extrinsic_count.val
def fz (d : jam_codec.WorkDigest) : Nat := d.extrinsic_size.val
def fe (d : jam_codec.WorkDigest) : Nat := d.export_count.val

/-- Five checked sums: their values, or `none` when one reaches $2^{64}$. -/
def DRes (o : Option DigestTotals) (g i x z e : Nat) : Prop :=
  match o with
  | some t => t.gas_used.val = g ∧ t.imports.val = i ∧ t.xt_count.val = x ∧ t.xt_size.val = z ∧
      t.exports.val = e
  | none => 2 ^ 64 ≤ g ∨ 2 ^ 64 ≤ i ∨ 2 ^ 64 ≤ x ∨ 2 ^ 64 ≤ z ∨ 2 ^ 64 ≤ e

theorem add_digest_spec (t : DigestTotals) (d : jam_codec.WorkDigest) :
    add_digest t d ⦃ o => DRes o (t.gas_used.val + fg d) (t.imports.val + fi d)
      (t.xt_count.val + fx d) (t.xt_size.val + fz d) (t.exports.val + fe d) ⦄ := by
  unfold add_digest
  simp only [fg, fi, fx, fz, fe]
  step with add_spec t.gas_used d.gas_used as ⟨o, ho⟩
  cases o with
  | none => simp only [Sum64] at ho; simp only [WP.spec_ok, DRes]; omega
  | some x =>
  simp only [Sum64] at ho; simp only
  step with add_spec t.imports d.import_count as ⟨o1, ho1⟩
  cases o1 with
  | none => simp only [Sum64] at ho1; simp only [WP.spec_ok, DRes]; omega
  | some x1 =>
  simp only [Sum64] at ho1; simp only
  step with add_spec t.xt_count d.extrinsic_count as ⟨o2, ho2⟩
  cases o2 with
  | none => simp only [Sum64] at ho2; simp only [WP.spec_ok, DRes]; omega
  | some x2 =>
  simp only [Sum64] at ho2; simp only
  step with add_spec t.xt_size d.extrinsic_size as ⟨o3, ho3⟩
  cases o3 with
  | none => simp only [Sum64] at ho3; simp only [WP.spec_ok, DRes]; omega
  | some x3 =>
  simp only [Sum64] at ho3; simp only
  step with add_spec t.exports d.export_count as ⟨o4, ho4⟩
  cases o4 with
  | none => simp only [Sum64] at ho4; simp only [WP.spec_ok, DRes]; omega
  | some x4 =>
  simp only [Sum64] at ho4
  simp only [WP.spec_ok, DRes]
  exact ⟨ho, ho1, ho2, ho3, ho4⟩

theorem add_digests_loop_spec (ds : Slice jam_codec.WorkDigest) (acc : DigestTotals) (k : Usize) :
    add_digests_loop ds acc k ⦃ o => DRes o
      (acc.gas_used.val + S fg (ds.val.drop k.val)) (acc.imports.val + S fi (ds.val.drop k.val))
      (acc.xt_count.val + S fx (ds.val.drop k.val)) (acc.xt_size.val + S fz (ds.val.drop k.val))
      (acc.exports.val + S fe (ds.val.drop k.val)) ⦄ := by
  unfold add_digests_loop
  simp only
  split
  · have hk : k.val < ds.val.length := by scalar_tac
    step as ⟨d, hd⟩
    subst hd
    step with add_digest_spec acc _ as ⟨o, ho⟩
    rw [List.drop_eq_getElem_cons hk]
    simp only [S, List.map_cons, List.sum_cons]
    cases o with
    | none => simp only [DRes] at ho; simp only [WP.spec_ok, DRes]; omega
    | some x =>
    simp only [DRes] at ho
    simp only
    step*
    rw [k1_post] at o_post
    revert o_post
    cases o <;> simp only [DRes, S] <;> omega
  · have : ds.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, DRes, S]
termination_by ds.length - k.val
decreasing_by all_goals first | (simp_all; done) | (simp_all; scalar_tac)

theorem add_digests_spec (t : DigestTotals) (ds : Slice jam_codec.WorkDigest) :
    add_digests t ds ⦃ o => DRes o (t.gas_used.val + S fg ds.val) (t.imports.val + S fi ds.val)
      (t.xt_count.val + S fx ds.val) (t.xt_size.val + S fz ds.val) (t.exports.val + S fe ds.val) ⦄ := by
  unfold add_digests
  simpa using add_digests_loop_spec ds t 0#usize

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- The reports on core `c`. -/
def onCore (c : Nat) (R : List jam_codec.WorkReport) : List jam_codec.WorkReport :=
  R.filter fun r => r.core.val = c

/-- A digest figure summed over the digests of the reports on core `c`. -/
def DG (f : jam_codec.WorkDigest → Nat) (c : Nat) (R : List jam_codec.WorkReport) : Nat :=
  S (fun r => S f r.digests.val) (onCore c R)

/-- $L(c)$ on Rust reports: the bundle lengths of the reports on core `c`. -/
def BL (c : Nat) (R : List jam_codec.WorkReport) : Nat :=
  S (fun r => r.spec.bundle_length.val) (onCore c R)

theorem onCore_cons_eq (c : Nat) (r : jam_codec.WorkReport) (R : List jam_codec.WorkReport)
    (h : r.core.val = c) : onCore c (r :: R) = r :: onCore c R := by
  simp [onCore, h]

theorem onCore_cons_ne (c : Nat) (r : jam_codec.WorkReport) (R : List jam_codec.WorkReport)
    (h : r.core.val ≠ c) : onCore c (r :: R) = onCore c R := by
  simp [onCore, h]

/-- Six checked sums: $R(c)$'s five figures and $L(c)$. -/
def ITRes (o : Option (DigestTotals × U64)) (g i x z e l : Nat) : Prop :=
  match o with
  | some (t, l') => DRes (some t) g i x z e ∧ l'.val = l
  | none => DRes none g i x z e ∨ 2 ^ 64 ≤ l

theorem incoming_totals_loop_spec (incoming : Slice jam_codec.WorkReport) (c : Usize)
    (t : DigestTotals) (l : U64) (i : Usize) :
    incoming_totals_loop incoming c t l i ⦃ o =>
      ITRes o (t.gas_used.val + DG fg c.val (incoming.val.drop i.val))
        (t.imports.val + DG fi c.val (incoming.val.drop i.val))
        (t.xt_count.val + DG fx c.val (incoming.val.drop i.val))
        (t.xt_size.val + DG fz c.val (incoming.val.drop i.val))
        (t.exports.val + DG fe c.val (incoming.val.drop i.val))
        (l.val + BL c.val (incoming.val.drop i.val)) ⦄ := by
  unfold incoming_totals_loop
  simp only
  split
  · have hi : i.val < incoming.val.length := by scalar_tac
    step as ⟨r, hr⟩
    subst hr
    step as ⟨k, hk⟩
    have hk' : k.val = (incoming.val[i.val]).core.val := by rw [hk, cast_u16_usize_val]
    rw [List.drop_eq_getElem_cons hi]
    split
    · rename_i hkc
      have hc : (incoming.val[i.val]).core.val = c.val := by rw [← hk', hkc]
      simp only [DG, BL, onCore_cons_eq _ _ _ hc, S, List.map_cons, List.sum_cons]
      step with add_digests_spec t _ as ⟨o, ho⟩
      rw [deref_val] at ho
      cases o with
      | none =>
        simp only [DRes] at ho
        simp only [WP.spec_ok, ITRes, DRes, S] at ho ⊢
        omega
      | some x =>
      simp only [DRes] at ho
      simp only
      step as ⟨b, hb⟩
      step with add_spec l b as ⟨o1, ho1⟩
      have hb' : b.val = (incoming.val[i.val]).spec.bundle_length.val := by
        rw [hb]; simp [UScalar.cast_val_eq]; scalar_tac
      cases o1 with
      | none =>
        simp only [Sum64] at ho1
        simp only [WP.spec_ok, ITRes]
        right; omega
      | some x1 =>
      simp only [Sum64] at ho1
      simp only
      step*
      rw [i4_post] at o_post
      revert o_post
      simp only [DG, BL, S] at *
      cases o with
      | none => simp only [ITRes, DRes]; omega
      | some p => obtain ⟨t', l'⟩ := p; simp only [ITRes, DRes]; omega
    · rename_i hkc
      have hc : (incoming.val[i.val]).core.val ≠ c.val := by
        intro h; apply hkc; apply UScalar.eq_of_val_eq; rw [hk', h]
      simp only [DG, BL, onCore_cons_ne _ _ _ hc]
      step*
      rw [i3_post] at o_post
      simpa [DG, BL] using o_post
  · have : incoming.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, ITRes, DRes, DG, BL, S, onCore]
termination_by incoming.length - i.val
decreasing_by all_goals scalar_tac

theorem incoming_totals_spec (incoming : Slice jam_codec.WorkReport) (c : Usize) :
    incoming_totals incoming c ⦃ o =>
      ITRes o (DG fg c.val incoming.val) (DG fi c.val incoming.val) (DG fx c.val incoming.val)
        (DG fz c.val incoming.val) (DG fe c.val incoming.val) (BL c.val incoming.val) ⦄ := by
  unfold incoming_totals DigestTotals.Insts.CoreDefaultDefault.default
  step*
  apply WP.spec_mono (incoming_totals_loop_spec incoming c _ 0#u64 0#usize)
  intro o ho
  have h0 : (core.default.DefaultU64.default).val = 0 := rfl
  simp only [List.drop_zero, h0, Nat.zero_add, UScalar.ofNatCore_val_eq] at ho
  exact ho

/-- A report's contribution to $D(c)$: $(r_s)_l + \mathsf{W}_G \lceil (r_s)_n \cdot 65/64 \rceil$. -/
def daOf (r : jam_codec.WorkReport) : Nat :=
  r.spec.bundle_length.val + 4104 * ((r.spec.segment_count.val * 65 + 63) / 64)

/-- A `u32` read as a `u64` keeps its value. -/
theorem cast_u32_u64_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; scalar_tac

/-- A `u16` read as a `u64` keeps its value. -/
theorem cast_u16_u64_val (x : U16) : (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; scalar_tac

theorem da_load_loop_spec (available : Slice jam_codec.WorkReport) (c : Usize) (d : U64) (i : Usize) :
    da_load_loop available c d i ⦃ o =>
      Sum64 o (d.val + S daOf (onCore c.val (available.val.drop i.val))) ⦄ := by
  unfold da_load_loop
  simp only
  split
  · have hi : i.val < available.val.length := by scalar_tac
    step as ⟨r, hr⟩
    subst hr
    step as ⟨k, hk⟩
    have hk' : k.val = (available.val[i.val]).core.val := by rw [hk, cast_u16_usize_val]
    rw [List.drop_eq_getElem_cons hi]
    split
    · rename_i hkc
      have hc : (available.val[i.val]).core.val = c.val := by rw [← hk', hkc]
      simp only [onCore_cons_eq _ _ _ hc, S, List.map_cons, List.sum_cons]
      step as ⟨n, hn⟩
      step as ⟨b, hb⟩
      have hn' : n.val = (available.val[i.val]).spec.segment_count.val := by rw [hn, cast_u16_u64_val]
      have hb' : b.val = (available.val[i.val]).spec.bundle_length.val := by rw [hb, cast_u32_u64_val]
      have hnb : n.val < 65536 := by rw [hn']; scalar_tac
      have hbb : b.val < 4294967296 := by rw [hb']; scalar_tac
      have hs : SEGMENT_SIZE.val = 4104 := by unfold SEGMENT_SIZE; rfl
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have hx0 : b.val + i7.val ≤ U64.max := by rw [hi7, hs, hi6, hi5, hi4]; scalar_tac
      step as ⟨x, hx⟩
      have hx' : x.val = daOf (available.val[i.val]) := by
        rw [hx, hi7, hs, hi6, hi5, hi4, hb', hn']; rfl
      step with add_spec d x as ⟨o, ho⟩
      rw [hx'] at ho
      cases o with
      | none => simp only [Sum64] at ho; simp only [WP.spec_ok, Sum64]; omega
      | some y =>
        simp only [Sum64] at ho
        simp only
        step*
        rw [i8_post] at o_post
        revert o_post
        cases o <;> simp only [Sum64, S] <;> omega
    · rename_i hkc
      have hc : (available.val[i.val]).core.val ≠ c.val := by
        intro h; apply hkc; apply UScalar.eq_of_val_eq; rw [hk', h]
      simp only [onCore_cons_ne _ _ _ hc]
      step*
  · have : available.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, Sum64, S, onCore]
termination_by available.length - i.val
decreasing_by all_goals scalar_tac

theorem da_load_spec (available : Slice jam_codec.WorkReport) (c : Usize) :
    da_load available c ⦃ o => Sum64 o (S daOf (onCore c.val available.val)) ⦄ := by
  unfold da_load
  apply WP.spec_mono (da_load_loop_spec available c 0#u64 0#usize)
  intro o ho; simpa using ho

/-- An assurance's vote for core `c`: 1 if its bitfield marks `c` (a missing bit is unset). -/
def popOf (c : Nat) (v : alloc.vec.Vec Bool) : Nat := if v.val.getD c false then 1 else 0

theorem popularity_loop_spec (bitfields : Slice (alloc.vec.Vec Bool)) (c : Usize) (p : U64) (i : Usize) :
    popularity_loop bitfields c p i ⦃ o =>
      Sum64 o (p.val + S (popOf c.val) (bitfields.val.drop i.val)) ⦄ := by
  unfold popularity_loop
  simp only
  split
  · have hi : i.val < bitfields.val.length := by scalar_tac
    step as ⟨v, hv⟩
    subst hv
    rw [List.drop_eq_getElem_cons hi]
    simp only [S, List.map_cons, List.sum_cons]
    split
    · rename_i hc
      step as ⟨b, hb⟩
      split
      · rename_i hbt
        have hp : popOf c.val (bitfields.val[i.val]) = 1 := by
          simp only [popOf]; rw [List.getD_eq_getElem _ _ (by scalar_tac)]; simp_all
        rw [hp]
        step with add_spec p 1#u64 as ⟨o, ho⟩
        cases o with
        | none => simp only [Sum64] at ho; simp only [WP.spec_ok, Sum64]; simp at ho; omega
        | some x =>
          simp only [Sum64] at ho
          simp only
          step*
          rw [i3_post] at o_post
          revert o_post
          cases o <;> simp only [Sum64, S] <;> omega
      · rename_i hbf
        have hp : popOf c.val (bitfields.val[i.val]) = 0 := by
          simp only [popOf]; rw [List.getD_eq_getElem _ _ (by scalar_tac)]; simp_all
        rw [hp]
        step*
        rw [i3_post] at o_post
        simpa [S] using o_post
    · rename_i hc
      have hp : popOf c.val (bitfields.val[i.val]) = 0 := by
        simp only [popOf]; rw [List.getD_eq_default _ _ (by scalar_tac)]; simp
      rw [hp]
      step*
      rw [i3_post] at o_post
      simpa [S] using o_post
  · have : bitfields.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, Sum64, S]
termination_by bitfields.length - i.val
decreasing_by all_goals scalar_tac

theorem popularity_spec (bitfields : Slice (alloc.vec.Vec Bool)) (c : Usize) :
    popularity bitfields c ⦃ o => Sum64 o (S (popOf c.val) bitfields.val) ⦄ := by
  unfold popularity
  apply WP.spec_mono (popularity_loop_spec bitfields c 0#u64 0#usize)
  intro o ho; simpa using ho

/-- jam-lean's $\pi'_C[k]$, written over the Rust inputs (`core_rec_eq` relates it to `coreStats`). -/
def coreRec (inc av : List jam_codec.WorkReport) (bf : List (alloc.vec.Vec Bool)) (k : Nat) :
    JAM.CoreRecord where
  daLoad := S daOf (onCore k av)
  popularity := S (popOf k) bf
  imports := DG fi k inc
  xtCount := DG fx k inc
  xtSize := DG fz k inc
  exports := DG fe k inc
  bundleLen := BL k inc
  gasUsed := DG fg k inc

/-- The result of the core update: the records, or `none` when one of jam-lean's has a field of
    $2^{64}$ or more. -/
def CResL (o : Option (alloc.vec.Vec CoreRecord)) (j : List JAM.CoreRecord) : Prop :=
  match o with
  | some x => x.val.map crec = j
  | none => ¬ ∀ r ∈ j, CFits r

theorem core_stats_loop_spec (n : Usize) (inc av : Slice jam_codec.WorkReport)
    (bf : Slice (alloc.vec.Vec Bool)) (out : alloc.vec.Vec CoreRecord) (c : Usize)
    (hout : out.length + (n.val - c.val) ≤ Usize.max) :
    core_stats_loop n inc av bf out c ⦃ o =>
      CResL o (out.val.map crec ++ (List.range' c.val (n.val - c.val)).map (coreRec inc.val av.val bf.val)) ⦄ := by
  unfold core_stats_loop
  split
  · rw [show n.val - c.val = (n.val - (c.val + 1)) + 1 by scalar_tac, List.range'_succ]
    step with incoming_totals_spec inc c as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [ITRes, DRes] at ho
      simp only [WP.spec_ok, CResL]
      intro h
      have := h (coreRec inc.val av.val bf.val c.val) (by simp)
      simp only [CFits, coreRec] at this
      omega
    | some p =>
    obtain ⟨t, l⟩ := p
    simp only [ITRes, DRes] at ho
    simp only
    step with da_load_spec av c as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only [Sum64] at ho1
      simp only [WP.spec_ok, CResL]
      intro h
      have := h (coreRec inc.val av.val bf.val c.val) (by simp)
      simp only [CFits, coreRec] at this
      omega
    | some x1 =>
    simp only [Sum64] at ho1
    simp only
    step with popularity_spec bf c as ⟨o2, ho2⟩
    cases o2 with
    | none =>
      simp only [Sum64] at ho2
      simp only [WP.spec_ok, CResL]
      intro h
      have := h (coreRec inc.val av.val bf.val c.val) (by simp)
      simp only [CFits, coreRec] at this
      omega
    | some x2 =>
    simp only [Sum64] at ho2
    simp only
    step*
    · simp [out1_post]; scalar_tac
    · rw [c1_post] at o_post
      have ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := ho
      have heq : out1.val.map crec ++ (List.range' (c.val + 1) (n.val - (c.val + 1))).map
            (coreRec inc.val av.val bf.val) =
          out.val.map crec ++ (c.val :: List.range' (c.val + 1) (n.val - (c.val + 1))).map
            (coreRec inc.val av.val bf.val) := by
        rw [out1_post]; simp [crec, coreRec, ho1, ho2, h1, h2, h3, h4, h5, h6]
      rw [heq] at o_post
      exact o_post
  · have : n.val - c.val = 0 := by scalar_tac
    simp [this, CResL]
termination_by n.val - c.val
decreasing_by all_goals scalar_tac

theorem filter_core_map (c : Nat) (R : List jam_codec.WorkReport) :
    (R.map workReport).filter (·.core == c) = (onCore c R).map workReport := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    by_cases h : r.core.val = c
    · simp [onCore, List.filter_cons, workReport, h] at ih ⊢; exact ih
    · simp [onCore, List.filter_cons, workReport, h] at ih ⊢; exact ih

theorem digest_sum (F : JAM.WorkDigest → Nat) (f : jam_codec.WorkDigest → Nat)
    (hF : ∀ d, F (workDigest d) = f d) (c : Nat) (R : List jam_codec.WorkReport) :
    ((((R.map workReport).filter (·.core == c)).flatMap (·.digests)).map F).sum = DG f c R := by
  rw [filter_core_map, DG]
  generalize onCore c R = L
  induction L with
  | nil => rfl
  | cons r L ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, S,
      List.sum_cons]
    congr 1
    simp only [workReport, List.map_map]
    congr 1
    apply List.map_congr_left; intro d _; simp [hF]

/-- $\pi'_C$ written over the Rust inputs is jam-lean's `coreStats` of the bridged inputs. -/
theorem coreStats_rust (params : JAM.Params) (inc av : List jam_codec.WorkReport)
    (bf : List (alloc.vec.Vec Bool)) :
    JAM.coreStats params (inc.map workReport) (av.map workReport) (bf.map (·.val)) =
      (List.range params.coreCount).map (coreRec inc av bf) := by
  rw [Spec.Statistics.coreStats_eq]
  apply List.map_congr_left
  intro k _
  simp only [coreRec]
  rw [digest_sum _ fi (fun _ => rfl), digest_sum _ fx (fun _ => rfl), digest_sum _ fz (fun _ => rfl),
    digest_sum _ fe (fun _ => rfl), digest_sum _ fg (fun _ => rfl), filter_core_map, filter_core_map]
  congr 1
  · simp only [List.map_map, S]
    congr 1
  · simp only [List.map_map, S]
    rfl
  · simp only [List.map_map, BL, S]
    congr 1

/-- $\pi'_C$ (GP §13.2): with `core_count` = $\mathsf{C}$, the Rust `core_stats` returns `some l`
    with `l` bridging to jam-lean's `coreStats` on the bridged reports and bitfields, or `none`
    exactly when some record of jam-lean's result has a field of $2^{64}$ or more (every bridged
    record fits, `cFits_crec`). It never panics. -/
theorem core_stats_spec (params : JAM.Params) (n : Usize) (inc av : Slice jam_codec.WorkReport)
    (bf : Slice (alloc.vec.Vec Bool)) (hc : params.coreCount = n.val) :
    core_stats n inc av bf ⦃ o =>
      CResL o (JAM.coreStats params (inc.val.map workReport) (av.val.map workReport)
        (bf.val.map (·.val))) ⦄ := by
  unfold core_stats
  apply WP.spec_mono (core_stats_loop_spec n inc av bf (alloc.vec.Vec.new _) 0#usize (by simp; scalar_tac))
  intro o ho
  rw [coreStats_rust, hc, List.range_eq_range']
  simpa using ho

/-- The parameter hypothesis of `validator_stats_spec` is satisfiable: at jam-lean's tiny chain
    ($\mathsf{E} = 12$) the theorem applies with `epoch_len = 12`. -/
theorem validator_stats_tiny (curr last : Slice ValidatorRecord) (priorSlot slot : U32)
    (assurers : Slice U16) (author : U16) (tc : U64) (pre : Slice jam_codec.Preimage)
    (act : Slice (Std.Array U8 32#usize)) (reporters : jam_codec.HashSet) :
    validator_stats 12#u32 curr last priorSlot slot assurers author tc pre act reporters ⦃ o =>
      VResP o (JAM.validatorStats JAM.Params.tiny (curr.val.map vrec) (last.val.map vrec)
        (vInput priorSlot slot assurers author tc pre act reporters)) ⦄ :=
  validator_stats_spec JAM.Params.tiny 12#u32 curr last priorSlot slot assurers author tc pre act
    reporters rfl

/-- The parameter hypothesis of `core_stats_spec` is satisfiable: at jam-lean's tiny chain
    ($\mathsf{C} = 2$) the theorem applies with `core_count = 2`. -/
theorem core_stats_tiny (inc av : Slice jam_codec.WorkReport) (bf : Slice (alloc.vec.Vec Bool)) :
    core_stats 2#usize inc av bf ⦃ o =>
      CResL o (JAM.coreStats JAM.Params.tiny (inc.val.map workReport) (av.val.map workReport)
        (bf.val.map (·.val))) ⦄ :=
  core_stats_spec JAM.Params.tiny 2#usize inc av bf rfl

end Refines.JamStatistics
