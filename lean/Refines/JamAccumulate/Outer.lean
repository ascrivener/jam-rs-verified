import Generated.JamAccumulate.Funs
import Refines.JamAccount
import Refines.JamAccumulate.Ctx
import Bridge.JamWork
import Bridge.JamAccumulation
import Bridge.JamAccOut
import Bridge.JamPvm.Program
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

/-! ## Values after `SortedMap::insert` -/

/-- After `SortedMap::insert m k v`, every entry is one of `m`'s or has value `v`: a property of all
    values is kept by inserting a value that has it. -/
theorem sortedMap_insert_vals_spec {K K' V : Type} [Ord K'] [BEq K'] [LawfulBEq K']
    [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]
    (inst : jam_collections.Key K) (bk : K → K') (hkey : KeyRefines inst bk)
    (m : jam_collections.SortedMap K V) (k : K) (v : V) (h : MapInv bk m)
    (hcap : m.val.length < Usize.max) :
    jam_collections.SortedMap.insert inst m k v ⦃ m' => ∀ e ∈ m'.val, e ∈ m.val ∨ e.value = v ⦄ := by
  unfold jam_collections.SortedMap.insert
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, _⟩ := hf
    step*
    have hset : (index_mut_back { key := e.key, value := v }).val =
        m.val.set i.val {m.val[i.val] with value := v} := by
      rw [index_mut_back_post, e_post]; simp [alloc.vec.Vec.set]
    intro x hx
    rw [hset] at hx
    rcases List.mem_or_eq_of_mem_set hx with h1 | h1
    · exact Or.inl h1
    · right; rw [h1]
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨hi, _, _⟩ := hf
    step*
    · intro x hx
      rw [v1_post] at hx
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with h1 | h1
      · exact Or.inl h1
      · right; rw [h1]
    · intro x hx
      rw [v1_post] at hx
      rcases (List.mem_insertIdx hi).mp hx with h1 | h1
      · right; rw [h1]
      · exact Or.inl h1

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
    (hxs : ∀ x ∈ xs.val, AcctInv x.value) (houtv : ∀ x ∈ out.val, AcctInv x.value)
    (h64 : 2 ^ 32 < Usize.max) :
    outer.collect_step_loop d n out xs i ⦃ r =>
      match r with
      | .Ok o => ((xs.val.drop i.val).map (entry u32Nat accountOf)).foldlM
          (collectF (accountsOf d) (accountsOf n)) (accountsOf out) = .ok (accountsOf o) ∧
          MapInv u32Nat o ∧ ∀ x ∈ o.val, AcctInv x.value
      | .Err e => ((xs.val.drop i.val).map (entry u32Nat accountOf)).foldlM
          (collectF (accountsOf d) (accountsOf n)) (accountsOf out) = .error (Bridge.Acc.accErrorOf e) ⦄ := by
  unfold outer.collect_step_loop
  simp only []
  split
  · have hlt : i.val < xs.val.length := by scalar_tac
    step as ⟨e, he⟩
    have hem : e ∈ xs.val := by rw [he]; exact List.getElem_mem hlt
    have hdrop : (xs.val.drop i.val).map (entry u32Nat accountOf) =
        (e.key.val, accountOf e.value) :: (xs.val.drop (i.val + 1)).map (entry u32Nat accountOf) := by
      rw [List.drop_eq_getElem_cons hlt, ← he]; rfl
    rw [hdrop, List.foldlM_cons]
    step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines d e.key hd as ⟨b, hb⟩
    have hb' : b = (accountsOf d).contains e.key.val := hb
    split
    · rename_i hbt
      step as ⟨i2, hi2⟩
      apply WP.spec_mono (collect_step_loop_spec d n out xs i2 hd hn hout hxs houtv h64)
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
        have hcapM : out.val.length < Usize.max := by have := mapInv_u32_length out hout; omega
        have hins := WP.spec_and
          (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines out e.key e.value hout hcapM)
          (sortedMap_insert_vals_spec _ u32Nat u32_keyRefines out e.key e.value hout hcapM)
        step with hins as ⟨out1, hout1, hinv1, hvals1⟩
        step as ⟨i2, hi2⟩
        have houtv1 : ∀ x ∈ out1.val, AcctInv x.value := fun x hx => by
          rcases hvals1 x hx with h | h
          · exact houtv x h
          · rw [h]; exact hxs e hem
        apply WP.spec_mono (collect_step_loop_spec d n out1 xs i2 hd hn hinv1 hxs houtv1 h64)
        intro r hr
        simp only [collectF, ← hb', ← hb1', hbf, hb1f, ↓reduceIte, Bool.false_eq_true, hi2] at hr ⊢
        simp only [Except.bind, Bind.bind]
        have hout1' : (accountsOf out).insert e.key.val (accountOf e.value) = accountsOf out1 :=
          hout1.symm
        rw [hout1']
        exact hr
  · simp only [WP.spec_ok]
    refine ⟨by simp [List.drop_eq_nil_of_le (show xs.val.length ≤ i.val by scalar_tac), pure, Except.pure], hout, houtv⟩
termination_by xs.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- **`collect_step` refines `Spec.Acc.collectStep`** (one service's step of `JAM.collectNew`,
    GP v0.8.1 eq. `accpar`): `Ok` with jam-lean's new accounts, or `Err` with jam-lean's conflict. The
    result keeps `AccountsInv`. -/
theorem collect_step_spec (d n acc : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hd : MapInv u32Nat d) (hn : AccountsInv n) (hacc : AccountsInv acc)
    (h64 : 2 ^ 32 < Usize.max) :
    outer.collect_step d n acc ⦃ r =>
      match r with
      | .Ok o => Spec.Acc.collectStep (accountsOf d) (accountsOf n) (accountsOf acc) =
          .ok (accountsOf o) ∧ AccountsInv o
      | .Err e => Spec.Acc.collectStep (accountsOf d) (accountsOf n) (accountsOf acc) =
          .error (Bridge.Acc.accErrorOf e) ⦄ := by
  unfold outer.collect_step
  have hcl : jam_collections.SortedMap.Insts.CoreCloneClone.clone jam_collections.U32.Insts.Jam_collectionsKey
      jam_account.ServiceAccount.Insts.CoreCloneClone n = ok n :=
    cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account n
  rw [hcl]; simp only [bind_ok]
  simp only [jam_collections.SortedMap.as_slice, bind_ok]
  have hxsv : (alloc.vec.Vec.deref acc).val = acc.val := by simp [alloc.vec.Vec.deref]
  apply WP.spec_mono (collect_step_loop_spec d n n (alloc.vec.Vec.deref acc) 0#usize hd hn.1 hn.1
    (fun x hx => hacc.2 x (by rw [← hxsv]; exact hx)) hn.2 h64)
  intro r hr
  unfold Spec.Acc.collectStep
  have hl : (accountsOf acc).toList = (alloc.vec.Vec.deref acc).val.map (entry u32Nat accountOf) := by
    rw [hxsv]; exact sortedMap_toList u32Nat accountOf acc hacc.1
  rw [hl]
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at hr
  cases r with
  | Ok o => exact ⟨hr.1, hr.2.1, hr.2.2⟩
  | Err e => exact hr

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

/-! ## $I$: integrating the provisions -/

/-- A map's entry count is its bridged size. -/
theorem mapInv_length_size {K K' V V' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
    [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]
    (bk : K → K') (bv : V → V') (m : jam_collections.SortedMap K V) (h : MapInv bk m) :
    m.val.length = (sortedMap bk bv m).size := by
  rw [← Std.ExtTreeMap.length_toList, sortedMap_toList bk bv m h, List.length_map]

/-- `SortedMap::get`: the bridged value, and the value is one of the map's. -/
theorem sortedMap_get_mem_spec {K K' V V' : Type} [Ord K'] [BEq K'] [LawfulBEq K']
    [Std.TransCmp (compare : K' → K' → Ordering)] [Std.LawfulEqCmp (compare : K' → K' → Ordering)]
    (inst : jam_collections.Key K) (bk : K → K') (bv : V → V') (hkey : KeyRefines inst bk)
    (m : jam_collections.SortedMap K V) (k : K) (h : MapInv bk m) :
    jam_collections.SortedMap.get inst m k ⦃ r =>
      r.map bv = (sortedMap bk bv m)[bk k]? ∧ ∀ a, r = some a → ∃ e ∈ m.val, e.value = a ⦄ := by
  unfold jam_collections.SortedMap.get
  step with sortedMap_find_spec inst bk hkey m k h as ⟨found, i, hf⟩
  unfold Found at hf
  split
  · simp only [↓reduceIte, *] at hf
    obtain ⟨hi, hk⟩ := hf
    step*
    refine ⟨?_, ?_⟩
    · rw [sortedMap_getElem?_of_found bk bv m h k i.val hi hk, e_post]; rfl
    · intro a ha
      simp only [Option.some.injEq] at ha
      exact ⟨m.val[i.val], List.getElem_mem hi, by rw [← ha, e_post]⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, *] at hf
    simp only [WP.spec_ok, Option.map_none]
    exact ⟨(sortedMap_getElem?_of_not_found bk bv m k i.val hf.2.1 hf.2.2).symm, fun _ h => by cases h⟩

/-- One provision's account change, on the bridged account: jam-lean's `provStep` body. -/
abbrev provAcct (a : JAM.ServiceAccount) (h : List UInt8) (i : List UInt8) (slot : Nat) :
    JAM.ServiceAccount :=
  { a.requestSet h i.length [slot] with preimages := a.preimages.insert h i }

theorem provided_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : jam_account.ServiceAccount) (slot : U32) (h : Std.Array U8 32#usize) (blob : Slice U8)
    (ha : AcctInv a) (hcapE : a.entries.val.length < Usize.max)
    (hcapP : a.preimages.val.length < Usize.max) :
    outer.provided inst a slot h blob ⦃ o =>
      match o with
      | none => ((accountOf a).requestGet (octets32 h) (sbytes blob).length == some []) = false
      | some a2 => ((accountOf a).requestGet (octets32 h) (sbytes blob).length == some []) = true ∧
          accountOf a2 = provAcct (accountOf a) (octets32 h) (sbytes blob) slot.val ∧ AcctInv a2 ∧
          a2.entries.val.length = a.entries.val.length ∧
          a2.preimages.val.length ≤ a.preimages.val.length + 1 ⦄ := by
  unfold outer.provided
  have hlen : (sbytes blob).length = blob.val.length := by simp [sbytes]
  step as ⟨z, hz⟩
  have hzv : z.val = blob.val.length := by
    rw [hz]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    apply Nat.mod_eq_of_lt
    have := blob.property; have hum : Usize.max < 2 ^ 64 := Bridge.Pvm.usize_max_lt
    have : blob.length = blob.val.length := rfl
    simp only [Slice.len_val]; omega
  step with Refines.JamAccount.request_get_spec inst hH a h z ha as ⟨o, ho⟩
  rw [hzv, ← hlen] at ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    rw [← ho]; rfl
  | some t =>
    simp only []
    have hget : (accountOf a).requestGet (octets32 h) (sbytes blob).length = some (slotsOf t.val) := by
      rw [← ho]; rfl
    step as ⟨b, hb⟩
    split
    · rename_i hbt
      have ht : t.val = [] := by
        have := hb ▸ hbt; simpa [alloc.vec.Vec.length] using this
      have hget' : (accountOf a).requestGet (octets32 h) (sbytes blob).length = some [] := by
        rw [hget, ht]; rfl
      have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone a = ok a := cloneId_account a
      rw [hcl]; simp only [bind_ok]
      have hzlt := Spec.Acc.requestGet_some_lt _ _ _ _ hget'
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = (sbytes blob).length := by
        rw [hi1]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        rw [hzv, ← hlen]; apply Nat.mod_eq_of_lt; omega
      step as ⟨sl, hsl⟩
      step with Refines.JamAccount.request_set_spec inst hH a h i1 sl ha hcapE
        (by rw [hsl]; simp; scalar_tac) as ⟨ok1, a21, hr1⟩
      have hslv : slotsOf sl.val = [slot.val] := by rw [hsl]; simp [slotsOf]
      rw [hi1v, hslv] at hr1
      rcases hr1 with ⟨_, hacc, hinv⟩ | ⟨_, hra, hbad⟩
      · step with Bridge.extend_from_slice_u8_spec (alloc.vec.Vec.new U8) blob (by simp) as ⟨b1, hb1⟩
        have hpre : (accountOf a21).preimages = (accountOf a).preimages := by
          rw [hacc, Spec.Acc.requestSet_preimages]
        have hlenP : a21.preimages.val.length = a.preimages.val.length := by
          rw [mapInv_length_size octets32 bytes _ hinv.2, mapInv_length_size octets32 bytes _ ha.2]
          exact congrArg Std.ExtTreeMap.size hpre
        step with sortedMap_insert_spec _ octets32 bytes octets32_keyRefines a21.preimages h b1 hinv.2
          (by omega) as ⟨sm, hsm, hsminv⟩
        refine ⟨by rw [hget']; rfl, ?_, ⟨hinv.1, hsminv⟩, ?_, ?_⟩
        · have hb1' : bytes b1 = sbytes blob := by simp [bytes, sbytes, hb1, alloc.vec.Vec.new]
          have e1 : accountOf { a21 with preimages := sm } =
              { accountOf a21 with preimages := sortedMap octets32 bytes sm } := rfl
          have hpre' : sortedMap octets32 bytes a21.preimages = (accountOf a).preimages := hpre
          rw [e1, hsm, hpre', hb1', hacc]
        · show a21.entries.val.length = a.entries.val.length
          rw [mapInv_length_size key27 bytes _ hinv.1, mapInv_length_size key27 bytes _ ha.1]
          have := Spec.Acc.requestSet_entries_size (accountOf a) (octets32 h) (sbytes blob).length
            [slot.val] [] hget'
          rw [← hacc] at this; exact this
        · show sm.val.length ≤ a.preimages.val.length + 1
          rw [mapInv_length_size octets32 bytes _ hsminv, hsm, ← hlenP,
            mapInv_length_size octets32 bytes _ hinv.2]
          exact Std.ExtTreeMap.size_insert_le
      · exfalso
        have hi := Spec.Acc.requestSet_items (accountOf a) (octets32 h) (sbytes blob).length
          [slot.val] [] hget'
        have hoc := Spec.Acc.requestSet_octets (accountOf a) (octets32 h) (sbytes blob).length
          [slot.val] [] hget'
        rw [hi, hoc] at hbad
        simp only [accountOf] at hbad
        rcases hbad with h1 | h1 <;> scalar_tac
    · rename_i hbf
      have ht : t.val ≠ [] := fun e => hbf (by rw [hb]; simp [alloc.vec.Vec.length, e])
      simp only [WP.spec_ok]
      rw [hget]
      simp [slotsOf, ht]

/-- The physical bounds `integrate_provisions` needs on each account, with `k` provisions left:
    the request dictionary fits, and the preimage dictionary can grow by `k`. -/
def ProvCap (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (k : Nat) : Prop :=
  ∀ e ∈ d.val, e.value.entries.val.length < Usize.max ∧ e.value.preimages.val.length + k < Usize.max

theorem provided_in_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (slot : U32) (p : ctx.Provision)
    (hd : AccountsInv d) (hcap : ProvCap d 1) :
    outer.provided_in inst d slot p ⦃ o =>
      match o with
      | none => Spec.Acc.provStep slot.val (accountsOf d) (Bridge.Acc.provOf p) = accountsOf d
      | some a2 => Spec.Acc.provStep slot.val (accountsOf d) (Bridge.Acc.provOf p) =
            (accountsOf d).insert p.service.val (accountOf a2) ∧ AcctInv a2 ∧
          ∃ e ∈ d.val, a2.entries.val.length = e.value.entries.val.length ∧
            a2.preimages.val.length ≤ e.value.preimages.val.length + 1 ⦄ := by
  unfold outer.provided_in
  obtain ⟨hv, hhv, hho⟩ := Refines.JamAccount.hash_sbytes hH (alloc.vec.Vec.deref p.blob)
  simp only [hhv, bind_ok]
  have hh32 : octets32 hv = (JAM.Blake2b.hash256 ⟨(sbytes (alloc.vec.Vec.deref p.blob)).toArray⟩).toList :=
    hho
  have hsb : sbytes (alloc.vec.Vec.deref p.blob) = bytes p.blob := by
    simp [sbytes, bytes, alloc.vec.Vec.deref]
  step with sortedMap_get_mem_spec _ u32Nat accountOf u32_keyRefines d p.service hd.1 as ⟨o, ho, hmem⟩
  have hget : (accountsOf d).get? p.service.val = o.map accountOf := by
    rw [Std.ExtTreeMap.get?_eq_getElem?, ho]; rfl
  unfold Spec.Acc.provStep
  simp only [Bridge.Acc.provOf, hget]
  cases o with
  | none => simp
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have ha : AcctInv a := hea ▸ hd.2 e he
    have hc := hcap e he
    rw [hea] at hc
    apply WP.spec_mono (provided_spec inst hH a slot hv (alloc.vec.Vec.deref p.blob) ha hc.1
      (by omega))
    intro r hr
    rw [hh32, hsb] at hr
    cases r with
    | none => simp only [Option.map_some, hr, Bool.false_eq_true, ↓reduceIte]
    | some a2 =>
      obtain ⟨hc1, hacc, hinv, hle, hpl⟩ := hr
      simp only [Option.map_some, hc1, ↓reduceIte]
      refine ⟨?_, hinv, e, he, by rw [hea]; exact hle, by rw [hea]; exact hpl⟩
      rw [hacc]

theorem ProvCap.mono {d : jam_collections.SortedMap U32 jam_account.ServiceAccount} {k k' : Nat}
    (h : ProvCap d k) (hk : k' ≤ k) : ProvCap d k' :=
  fun e he => ⟨(h e he).1, by have := (h e he).2; omega⟩

theorem integrate_provisions_loop_spec {T : Type} (inst : jam_hash.Blake2b256 T)
    (hH : HashRefines inst.hash256) (slot : U32) (p : Slice ctx.Provision)
    (out : jam_collections.SortedMap U32 jam_account.ServiceAccount) (k : Usize)
    (hk : k.val ≤ p.length) (hd : AccountsInv out) (hcap : ProvCap out (p.length - k.val))
    (h64 : 2 ^ 32 < Usize.max) :
    outer.integrate_provisions_loop inst slot p out k ⦃ r =>
      accountsOf r = ((p.val.drop k.val).map Bridge.Acc.provOf).foldl (Spec.Acc.provStep slot.val)
        (accountsOf out) ∧ AccountsInv r ⦄ := by
  unfold outer.integrate_provisions_loop
  simp only []
  split
  · have hlt : k.val < p.val.length := by scalar_tac
    step as ⟨p1, hp1⟩
    have hdrop : (p.val.drop k.val).map Bridge.Acc.provOf =
        Bridge.Acc.provOf p1 :: (p.val.drop (k.val + 1)).map Bridge.Acc.provOf := by
      rw [List.drop_eq_getElem_cons hlt, ← hp1]; rfl
    rw [hdrop, List.foldl_cons]
    have hpl : p.length = p.val.length := rfl
    step with provided_in_spec inst hH out slot p1 hd (hcap.mono (by omega)) as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [bind_ok]
      step as ⟨k1, hk1⟩
      apply WP.spec_mono (integrate_provisions_loop_spec inst hH slot p out k1 (by scalar_tac) hd
        (hcap.mono (by omega)) h64)
      intro r hr
      have ho' : Spec.Acc.provStep slot.val (accountsOf out) (Bridge.Acc.provOf p1) = accountsOf out := ho
      rw [ho']; rw [hk1] at hr; exact hr
    | some a2 =>
      obtain ⟨hstep, hinv2, e0, he0, hle, hpl0⟩ := ho
      simp only []
      have hcapM : out.val.length < Usize.max := by
        have := mapInv_u32_length out hd.1; omega
      have hins := WP.spec_and
        (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines out p1.service a2 hd.1 hcapM)
        (sortedMap_insert_vals_spec _ u32Nat u32_keyRefines out p1.service a2 hd.1 hcapM)
      step with hins as ⟨out1, hout1, hmi1, hvals⟩
      step as ⟨k1, hk1⟩
      have hd1 : AccountsInv out1 := ⟨hmi1, fun e he => by
        rcases hvals e he with h1 | h1
        · exact hd.2 e h1
        · rw [h1]; exact hinv2⟩
      have hcap1 : ProvCap out1 (p.length - k1.val) := by
        intro e he
        rw [hk1]
        rcases hvals e he with h1 | h1
        · have := hcap e h1; exact ⟨this.1, by omega⟩
        · rw [h1]
          have := hcap e0 he0
          exact ⟨by omega, by omega⟩
      apply WP.spec_mono (integrate_provisions_loop_spec inst hH slot p out1 k1 (by scalar_tac) hd1
        hcap1 h64)
      intro r hr
      rw [hk1] at hr
      refine ⟨?_, hr.2⟩
      rw [hr.1, hstep]
      congr 1
  · simp only [WP.spec_ok]
    simp [List.drop_eq_nil_of_le (show p.val.length ≤ k.val by scalar_tac), hd]
termination_by p.length - k.val
decreasing_by all_goals scalar_decr_tac

/-- **`integrate_provisions` refines `JAM.integrateProvisions`'s fold** ($I$, GP v0.8.1 §12.2):
    on accounts satisfying `AccountsInv`, with room for the provisions (`ProvCap`), the result is
    jam-lean's fold of `provStep` over the bridged provisions, in order, and keeps `AccountsInv`. -/
theorem integrate_provisions_spec {T : Type} (inst : jam_hash.Blake2b256 T)
    (hH : HashRefines inst.hash256) (d : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (slot : U32) (p : Slice ctx.Provision) (hd : AccountsInv d) (hcap : ProvCap d p.length)
    (h64 : 2 ^ 32 < Usize.max) :
    outer.integrate_provisions inst d slot p ⦃ r =>
      accountsOf r = (p.val.map Bridge.Acc.provOf).foldl (Spec.Acc.provStep slot.val) (accountsOf d) ∧
      AccountsInv r ⦄ := by
  unfold outer.integrate_provisions
  have hcl : jam_collections.SortedMap.Insts.CoreCloneClone.clone jam_collections.U32.Insts.Jam_collectionsKey
      jam_account.ServiceAccount.Insts.CoreCloneClone d = ok d :=
    cloneId_sortedMap jam_collections.U32.Insts.Jam_collectionsKey cloneId_account d
  rw [hcl]; simp only [bind_ok]
  apply WP.spec_mono (integrate_provisions_loop_spec inst hH slot p d 0#usize (by simp) hd
    (by simpa using hcap) h64)
  intro r hr
  simpa using hr

end Refines.JamAccumulate.Outer
