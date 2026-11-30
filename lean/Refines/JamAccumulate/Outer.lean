import Generated.JamAccumulate.Funs
import Refines.JamAccount
import Refines.JamAccumulate.Ctx
import Bridge.JamWork
import Bridge.JamAccumulation
import Bridge.JamAccOut
import Spec.JamAccumulate.Accumulation

/-! # Outer accumulation refines jam-lean's (GP v0.8.1 §12.2)

`crates/jam-accumulate/src/outer.rs` against jam-lean's `partitionXfers` (through
`Spec.Acc.partitionXfers_cons`). The Rust accumulator of transfer destinations appends where
jam-lean's prepends, so the loop invariant relates it to jam-lean's list reversed. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate.Outer

open jam_accumulate Bridge Bridge.Account Bridge.JamCollections Refines.JamCollections

/-- jam-lean's effective supervisor on the bridged accounts. -/
abbrev E (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) : Nat → Nat :=
  JAM.effectiveSupervisor (accountsOf d)

theorem has_loop_spec (s : Slice U32) (x : U32) (i : Usize) (_hi : i.val ≤ s.length) :
    outer.has_loop s x i ⦃ r => (r = true ↔ x ∈ s.val.drop i.val) ⦄ := by
  unfold outer.has_loop
  simp only []
  split
  · have hlt : i.val < s.val.length := by scalar_tac
    step*
    · have hm : s.val[i.val] ∈ s.val.drop i.val := by
        rw [List.drop_eq_getElem_cons hlt]; exact List.mem_cons_self
      simp_all
    · rw [‹r = true ↔ _›, List.drop_eq_getElem_cons hlt (l := s.val), ‹i3.val = _›]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (e | h)
        · exact absurd (by simp_all) ‹¬ _›
        · exact h
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    simp [List.drop_eq_nil_of_le (show s.val.length ≤ i.val by scalar_tac)]
termination_by s.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem has_spec (s : Slice U32) (x : U32) :
    outer.has s x ⦃ r => r = (s.val.map (·.val)).contains x.val ⦄ := by
  unfold outer.has
  apply WP.spec_mono (has_loop_spec s x 0#usize (by scalar_tac))
  intro r hr
  rw [Bool.eq_iff_iff, hr]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero]
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · intro h; exact ⟨x, h, rfl⟩
  · rintro ⟨a, ha, e⟩; rw [← UScalar.eq_of_val_eq e]; simpa using ha

theorem supervises_one_loop_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : MapInv u32Nat d) (i : Slice U32) (dest : U32) (k : Usize) (_hk : k.val ≤ i.length) :
    outer.supervises_one_loop d i dest k ⦃ r =>
      r = ((i.val.drop k.val).map (·.val)).any (fun x => x != dest.val && E d x == dest.val) ⦄ := by
  unfold outer.supervises_one_loop
  simp only []
  split
  · have hlt : k.val < i.val.length := by scalar_tac
    have hdrop : (i.val.drop k.val).map (·.val) =
        (i.val[k.val]).val :: (i.val.drop (k.val + 1)).map (·.val) := by
      rw [List.drop_eq_getElem_cons hlt]; rfl
    step as ⟨i2, hi2⟩
    rw [hdrop]
    split
    · rename_i hne
      step with Refines.JamAccount.effective_supervisor_spec d i2 hd as ⟨i3, hi3⟩
      have hne' : i2.val ≠ dest.val := fun e => by simp [UScalar.eq_of_val_eq e] at hne
      split
      · rename_i he
        simp only [WP.spec_ok, List.any_cons, ← hi2]
        simp [hne', ← hi3, he]
      · rename_i he
        step as ⟨k1, hk1⟩
        apply WP.spec_mono (supervises_one_loop_spec d hd i dest k1 (by scalar_tac))
        intro r hr
        have he' : ¬ E d i2.val = dest.val := fun e => he (UScalar.eq_of_val_eq (hi3.trans e))
        rw [hr, hk1]; simp [← hi2, he']
    · rename_i he
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (supervises_one_loop_spec d hd i dest k1 (by scalar_tac))
      intro r hr
      have he' : i2 = dest := by simp only [bne_iff_ne, ne_eq, not_not] at he; exact he
      rw [hr, hk1]; simp [← hi2, he']
  · simp [List.drop_eq_nil_of_le (show i.val.length ≤ k.val by scalar_tac)]
termination_by i.length - k.val
decreasing_by all_goals scalar_decr_tac

/-- Whether a transfer waits: jam-lean's `q` in `partitionXfers`, with the accumulator `il`. -/
def Waits (s : List Nat) (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (il : List Nat)
    (dest : Nat) : Bool :=
  ((accountsOf d).contains dest && (s.contains (E d dest) || il.contains (E d dest)) &&
      E d dest != dest) ||
    il.any fun x => x != dest && E d x == dest

theorem waits_spec (s : Slice U32) (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : MapInv u32Nat d) (i : Slice U32) (dest : U32) :
    outer.waits s d i dest ⦃ r =>
      r = Waits (s.val.map (·.val)) d (i.val.map (·.val)).reverse dest.val ⦄ := by
  unfold outer.waits
  step with Refines.JamAccount.effective_supervisor_spec d dest hd as ⟨e, he⟩
  step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines d dest hd as ⟨b, hb⟩
  have hsup := supervises_one_loop_spec d hd i dest 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hsup
  have hne : (e != dest) = (e.val != dest.val) := by
    by_cases h : e = dest
    · rw [h]; try simp
    · have : e.val ≠ dest.val := fun h2 => h (UScalar.eq_of_val_eq h2)
      have h1 : (e != dest) = true := by simpa using h
      have h2 : (e.val != dest.val) = true := by simpa using this
      rw [h1, h2]
  have hok : ∀ (sl : Slice U32), outer.has sl e = ok ((sl.val.map (·.val)).contains e.val) :=
    fun sl => ok_of_spec_eq (WP.spec_mono (has_spec sl e) (fun r h => h.symm))
  have hrev : ∀ (l : List Nat) (x : Nat), l.reverse.contains x = l.contains x := by
    intro l x; simp
  unfold Waits outer.supervises_one
  simp only [List.any_reverse, hrev, hok]
  rw [show E d dest.val = e.val from he.symm, hne]
  have hb' : b = (accountsOf d).contains dest.val := hb
  rw [← hb']
  cases b <;> cases (s.val.map (·.val)).contains e.val <;>
    cases (i.val.map (·.val)).contains e.val <;> cases (e.val != dest.val) <;>
    first
      | simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_false, WP.spec_ok]; done
      | simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_false, WP.spec_ok]
          using hsup

/-- The transfers of a slice from index `k`, bridged. -/
abbrev xfers (t : Slice jam_work.DeferredTransfer) (k : Nat) : List JAM.DeferredTransfer :=
  (t.val.drop k).map Bridge.Work.transferOf

theorem partition_xfers_loop_spec (s : Slice U32)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : MapInv u32Nat d)
    (t : Slice jam_work.DeferredTransfer) (bang wait : alloc.vec.Vec jam_work.DeferredTransfer)
    (iv : alloc.vec.Vec U32) (k : Usize) (_hk : k.val ≤ t.length) (hb : bang.length ≤ k.val)
    (hw : wait.length ≤ k.val) (hiv : iv.length ≤ k.val) :
    outer.partition_xfers_loop s d t bang wait iv k ⦃ r =>
      let p := JAM.partitionXfers (s.val.map (·.val)) (accountsOf d) (xfers t k.val)
        (iv.val.map (·.val)).reverse
      r.1.val.map Bridge.Work.transferOf = bang.val.map Bridge.Work.transferOf ++ p.1 ∧
      r.2.val.map Bridge.Work.transferOf = wait.val.map Bridge.Work.transferOf ++ p.2 ⦄ := by
  unfold outer.partition_xfers_loop
  simp only []
  split
  · have hlt : k.val < t.val.length := by scalar_tac
    step as ⟨dt, hdt⟩
    have hx : xfers t k.val = Bridge.Work.transferOf dt :: xfers t (k.val + 1) := by
      simp only [xfers]; rw [List.drop_eq_getElem_cons hlt, ← hdt]; rfl
    step with waits_spec s d hd (alloc.vec.Vec.deref iv) dt.dest as ⟨q, hq⟩
    simp only [alloc.vec.Vec.deref, Slice.from_val] at hq
    rw [hx, Spec.Acc.partitionXfers_cons]
    have hqW : ((accountsOf d).contains (Bridge.Work.transferOf dt).dest &&
          ((s.val.map (·.val)).contains (E d (Bridge.Work.transferOf dt).dest) ||
            (iv.val.map (·.val)).reverse.contains (E d (Bridge.Work.transferOf dt).dest)) &&
          E d (Bridge.Work.transferOf dt).dest != (Bridge.Work.transferOf dt).dest ||
        (iv.val.map (·.val)).reverse.any fun x =>
          x != (Bridge.Work.transferOf dt).dest && E d x == (Bridge.Work.transferOf dt).dest) = q := by
      rw [hq]; rfl
    simp only [hqW]
    have hcl : jam_work.DeferredTransfer.Insts.CoreCloneClone.clone dt = ok dt := cloneId_transfer dt
    cases q
    · -- the transfer goes through now
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_eq_true']
      step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines d dt.dest hd as ⟨b, hb'⟩
      have hb2 : b = (accountsOf d).contains (Bridge.Work.transferOf dt).dest := hb'
      rw [← hb2]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_eq_false]
        rw [hcl]; simp only [bind_ok]
        step with alloc.vec.Vec.push_spec bang dt (by scalar_tac) as ⟨bang2, hbang2⟩
        step as ⟨k1, hk1⟩
        apply WP.spec_mono (partition_xfers_loop_spec s d hd t bang2 wait iv k1 (by scalar_tac)
          (by simp [alloc.vec.Vec.length, hbang2]; scalar_tac) (by scalar_tac) (by scalar_tac))
        rintro r ⟨h1, h2⟩
        rw [hk1] at h1 h2
        exact ⟨by rw [h1, hbang2]; simp, h2⟩
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        step with alloc.vec.Vec.push_spec iv dt.dest (by scalar_tac) as ⟨iv2, hiv2⟩
        rw [hcl]; simp only [bind_ok]
        step with alloc.vec.Vec.push_spec bang dt (by scalar_tac) as ⟨bang2, hbang2⟩
        step as ⟨k1, hk1⟩
        apply WP.spec_mono (partition_xfers_loop_spec s d hd t bang2 wait iv2 k1 (by scalar_tac)
          (by simp [alloc.vec.Vec.length, hbang2]; scalar_tac) (by scalar_tac)
          (by simp [alloc.vec.Vec.length, hiv2]; scalar_tac))
        rintro r ⟨h1, h2⟩
        rw [hk1, hiv2] at h1 h2
        simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h1 h2
        exact ⟨by rw [h1, hbang2]; simp [Bridge.Work.transferOf], h2⟩
    · -- the transfer waits
      simp only [↓reduceIte, Bool.true_or]
      rw [hcl]; simp only [bind_ok]
      step with alloc.vec.Vec.push_spec wait dt (by scalar_tac) as ⟨wait2, hwait2⟩
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (partition_xfers_loop_spec s d hd t bang wait2 iv k1 (by scalar_tac)
        (by scalar_tac) (by simp [alloc.vec.Vec.length, hwait2]; scalar_tac) (by scalar_tac))
      rintro r ⟨h1, h2⟩
      rw [hk1] at h1 h2
      exact ⟨h1, by rw [h2, hwait2]; simp⟩
  · simp only [WP.spec_ok]
    have : xfers t k.val = [] := by
      simp [xfers, List.drop_eq_nil_of_le (show t.val.length ≤ k.val by scalar_tac)]
    rw [this, Spec.Acc.partitionXfers_nil]; simp
termination_by t.length - k.val
decreasing_by all_goals scalar_decr_tac

/-- **`partition_xfers` refines `JAM.partitionXfers`** ($T$, GP v0.8.1 eq. `accseq`): with the
    service ids `s` and accounts `d` bridged, the two lists are jam-lean's `(t^!, t^Q)`. -/
theorem partition_xfers_spec (s : Slice U32)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (hd : MapInv u32Nat d)
    (t : Slice jam_work.DeferredTransfer) :
    outer.partition_xfers s d t ⦃ r =>
      (r.1.val.map Bridge.Work.transferOf, r.2.val.map Bridge.Work.transferOf) =
        JAM.partitionXfers (s.val.map (·.val)) (accountsOf d) (t.val.map Bridge.Work.transferOf) [] ⦄ := by
  unfold outer.partition_xfers
  apply WP.spec_mono (partition_xfers_loop_spec s d hd t _ _ _ 0#usize (by simp) (by simp)
    (by simp) (by simp))
  rintro r ⟨h1, h2⟩
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, List.nil_append, List.reverse_nil, xfers,
    UScalar.ofNatCore_val_eq, List.drop_zero] at h1 h2
  rw [h1, h2]

/-! ## $\mathbf{n}$: the accounts each service created -/

/-- A map with strictly ascending `u32` keys has at most $2^{32}$ entries. -/
theorem mapInv_u32_length {V : Type} (m : jam_collections.SortedMap U32 V) (h : MapInv u32Nat m) :
    m.val.length ≤ 2 ^ 32 := by
  have hnd : (m.val.map fun e => u32Nat e.key).Nodup := Spec.Collections.asc_nodup h
  have hsub : (m.val.map fun e => u32Nat e.key) ⊆ List.range (2 ^ 32) := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_range, u32Nat]
    have := e.key.hBounds; simpa using this
  have := (hnd.subperm hsub).length_le
  simpa using this

/-- `collectStep`'s fold function, with `n` the accumulated new accounts before this service. -/
abbrev collectF (d n : JAM.Accounts) : JAM.Accounts → Nat × JAM.ServiceAccount →
    Except JAM.AccumulationError JAM.Accounts := fun n' p =>
  if d.contains p.1 then .ok n'
  else if n.contains p.1 then .error (.newServiceConflict p.1)
  else .ok (n'.insert p.1 p.2)

theorem collect_step_loop_spec (d n out : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (xs : Slice (jam_collections.Entry U32 jam_account.ServiceAccount)) (i : Usize)
    (hd : MapInv u32Nat d) (hn : MapInv u32Nat n) (hout : MapInv u32Nat out)
    (h64 : 2 ^ 32 < Usize.max) :
    outer.collect_step_loop d n out xs i ⦃ r =>
      match r with
      | .Ok o => ((xs.val.drop i.val).map (entry u32Nat accountOf)).foldlM
          (collectF (accountsOf d) (accountsOf n)) (accountsOf out) = .ok (accountsOf o) ∧
          MapInv u32Nat o
      | .Err e => ((xs.val.drop i.val).map (entry u32Nat accountOf)).foldlM
          (collectF (accountsOf d) (accountsOf n)) (accountsOf out) = .error (Bridge.Acc.accErrorOf e) ⦄ := by
  unfold outer.collect_step_loop
  simp only []
  split
  · have hlt : i.val < xs.val.length := by scalar_tac
    step as ⟨e, he⟩
    have hdrop : (xs.val.drop i.val).map (entry u32Nat accountOf) =
        (e.key.val, accountOf e.value) :: (xs.val.drop (i.val + 1)).map (entry u32Nat accountOf) := by
      rw [List.drop_eq_getElem_cons hlt, ← he]; rfl
    rw [hdrop, List.foldlM_cons]
    step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines d e.key hd as ⟨b, hb⟩
    have hb' : b = (accountsOf d).contains e.key.val := hb
    split
    · rename_i hbt
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (collect_step_loop_spec d n out xs i2 hd hn hout h64)
      intro r hr
      simp only [collectF, ← hb', hbt, ↓reduceIte, hi2] at hr ⊢
      exact hr
    · rename_i hbf
      step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines n e.key hn as ⟨b1, hb1⟩
      have hb1' : b1 = (accountsOf n).contains e.key.val := hb1
      split
      · rename_i hb1t
        simp only [WP.spec_ok, collectF, ← hb', ← hb1', hb1t, hbf, ↓reduceIte,
          Bool.false_eq_true]
        rfl
      · rename_i hb1f
        have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone e.value = ok e.value :=
          cloneId_account e.value
        rw [hcl]; simp only [bind_ok]
        step with sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines out e.key e.value hout
          (by have := mapInv_u32_length out hout; omega) as ⟨out1, hout1, hinv1⟩
        step as ⟨i2, hi2⟩
        apply WP.spec_mono (collect_step_loop_spec d n out1 xs i2 hd hn hinv1 h64)
        intro r hr
        simp only [collectF, ← hb', ← hb1', hbf, hb1f, ↓reduceIte, Bool.false_eq_true, hi2] at hr ⊢
        simp only [Except.bind, Bind.bind]
        have hout1' : (accountsOf out).insert e.key.val (accountOf e.value) = accountsOf out1 :=
          hout1.symm
        rw [hout1']
        exact hr
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show xs.val.length ≤ i.val by scalar_tac), pure, Except.pure, hout]
termination_by xs.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- **`collect_step` refines `Spec.Acc.collectStep`** (one service's step of `JAM.collectNew`,
    GP v0.8.1 eq. `accpar`): `Ok` with jam-lean's new accounts, or `Err` with jam-lean's conflict. The
    result keeps `MapInv`. -/
theorem collect_step_spec (d n acc : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : MapInv u32Nat d) (hn : MapInv u32Nat n) (hacc : MapInv u32Nat acc)
    (h64 : 2 ^ 32 < Usize.max) :
    outer.collect_step d n acc ⦃ r =>
      match r with
      | .Ok o => Spec.Acc.collectStep (accountsOf d) (accountsOf n) (accountsOf acc) =
          .ok (accountsOf o) ∧ MapInv u32Nat o
      | .Err e => Spec.Acc.collectStep (accountsOf d) (accountsOf n) (accountsOf acc) =
          .error (Bridge.Acc.accErrorOf e) ⦄ := by
  unfold outer.collect_step
  have hcl : jam_collections.SortedMap.Insts.CoreCloneClone.clone jam_collections.U32.Insts.Jam_collectionsKey
      jam_account.ServiceAccount.Insts.CoreCloneClone n = ok n :=
    cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account n
  rw [hcl]; simp only [bind_ok]
  step with sortedMap_as_slice_spec _ u32Nat accountOf acc hacc as ⟨xs, hxs⟩
  apply WP.spec_mono (collect_step_loop_spec d n n xs 0#usize hd hn hn h64)
  intro r hr
  unfold Spec.Acc.collectStep
  have hl : (accountsOf acc).toList = xs.val.map (entry u32Nat accountOf) := hxs.symm
  rw [hl]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hr
  exact hr

/-! ## $R$ and $N$ -/

@[step]
theorem pick_spec (o a b : U32) : outer.pick o a b ⦃ r => r.val = JAM.pick o.val a.val b.val ⦄ := by
  unfold outer.pick
  rw [Spec.Acc.pick_eq]
  split
  · rename_i h; simp [h]
  · rename_i h
    have : a.val ≠ o.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [this]

/-- `discarded` is $N$'s test (`Spec.Acc.discardIfBoth_eq`) on the bridged outcomes. -/
theorem discarded_spec (s u : U32) (os ou : outer.AccOut) (hos : SetInv u32Nat os.modified)
    (hou : SetInv u32Nat ou.modified) :
    outer.discarded s u os ou ⦃ r =>
      (r = true ↔ ((Bridge.Acc.accOutOf os).modified.contains s.val ∧ u.val ≠ s.val ∧
        (Bridge.Acc.accOutOf ou).modified.contains s.val)) ⦄ := by
  unfold outer.discarded
  step with sortedSet_contains_spec _ u32Nat u32_keyRefines os.modified s hos as ⟨b, hb⟩
  have hb' : b = (Bridge.Acc.accOutOf os).modified.contains s.val := hb
  have hne : (u != s) = true ↔ u.val ≠ s.val :=
    ⟨fun h e => by simp [UScalar.eq_of_val_eq e] at h, fun h => by simpa using fun e => h (by rw [e])⟩
  split
  · rename_i hbt
    split
    · rename_i hus
      step with sortedSet_contains_spec _ u32Nat u32_keyRefines ou.modified s hou as ⟨b1, hb1⟩
      have hb1' : b1 = (Bridge.Acc.accOutOf ou).modified.contains s.val := hb1
      rw [hb1', ← hb']
      simp [hbt, hne.mp hus]
    · rename_i hus
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
      intro _ h; exact absurd (hne.mpr h) hus
  · rename_i hbf
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro h; rw [← hb'] at h; exact absurd h hbf

end Refines.JamAccumulate.Outer
