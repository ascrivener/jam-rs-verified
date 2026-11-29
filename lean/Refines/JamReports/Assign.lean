import Refines.JamReports.Checks
import Refines.JamShuffle
import Refines.JamCollections

/-! # Reports (`crates/jam-reports`): guarantor assignments $\mathbf{M}$ and $\mathbf{M}^\ast$ -/

open Aeneas Aeneas.Std Result

namespace Refines.JamReports

open jam_reports Bridge Bridge.Work Bridge.JamCollections Refines.JamCodec Refines.JamCollections

@[step] theorem nat_div_spec (a b : U64) : assign.nat_div a b ⦃ r => r.val = a.val / b.val ⦄ := by
  unfold assign.nat_div
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : b.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    step*

@[step] theorem nat_mod_spec (a b : U64) : assign.nat_mod a b ⦃ r => r.val = a.val % b.val ⦄ := by
  unfold assign.nat_mod
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : b.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    step*

@[step] theorem null_ed_key_spec : assign.null_ed_key ⦃ k => octets32 k = JAM.nullEdKey ⦄ := by
  unfold assign.null_ed_key
  step*
  rw [Spec.Reports.nullEdKey_eq]
  simp [octets32, k_post, Array.repeat, List.replicate]

/-- The values of a `u64` list. -/
def nats (l : List U64) : List Nat := l.map (·.val)

theorem rotate_loop_spec (c : Slice U64) (n m : U64) (out : alloc.vec.Vec U64) (i : Usize)
    (hi : i.val ≤ c.length) (hout : out.length = i.val)
    (hc : ∀ x ∈ c.val, x.val + n.val ≤ U64.max) :
    assign.rotate_loop c n m out i ⦃ r =>
      nats r.val = nats out.val ++ (c.val.drop i.val).map fun x => (x.val + n.val) % m.val ⦄ := by
  unfold assign.rotate_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    have hb := hc x (by rw [hx]; exact List.getElem_mem _)
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have hcap : out.length < Usize.max := by have := c.property; scalar_tac
    step as ⟨o1, ho1⟩
    step as ⟨i1, hi1⟩
    step with rotate_loop_spec c n m o1 i1 (by scalar_tac) (by simp [ho1, hout, hi1]) hc as ⟨r, hr⟩
    rw [hr, ho1, hi1, List.drop_eq_getElem_cons (l := c.val) (i := i.val) (by scalar_tac)]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, hz, hy, hx]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp
termination_by c.length - i.val
decreasing_by scalar_decr_tac

/-- $R(\mathbf{c}, n)$, when no $c_i + n$ overflows a `u64`. -/
@[step] theorem rotate_spec (c : Slice U64) (n : U64) (hc : ∀ x ∈ c.val, x.val + n.val ≤ U64.max) :
    assign.rotate c n ⦃ r => nats r.val = JAM.rotate (nats c.val) n.val ⦄ := by
  unfold assign.rotate
  rw [Spec.Reports.rotate_eq]
  step as ⟨q, hq⟩
  step as ⟨m, hm⟩
  step with rotate_loop_spec c n m (alloc.vec.Vec.new U64) 0#usize (by simp) (by simp) hc as ⟨r, hr⟩
  rw [hr]
  have hmv : m.val = c.val.length / 3 := by
    rw [hm, UScalar.cast_val_eq, hq]
    apply Nat.mod_eq_of_lt
    have hl : c.val.length ≤ Usize.max := c.property
    have := usize_max_le
    show _ < 2 ^ 64
    simp only [Slice.len_val, slice_length]; omega
  simp [nats, hmv, Function.comp_def]

theorem thirds_loop_spec (v : Usize) (out : alloc.vec.Vec U64) (i : Usize) (hi : i.val ≤ v.val)
    (hout : out.length = i.val) :
    assign.thirds_loop v out i ⦃ r =>
      nats r.val = nats out.val ++ (List.range' i.val (v.val - i.val)).map (· / 3) ⦄ := by
  unfold assign.thirds_loop
  split
  · rename_i hlt
    step as ⟨q, hq⟩
    step as ⟨q', hq'⟩
    have hcap : out.length < Usize.max := by scalar_tac
    step as ⟨o1, ho1⟩
    step as ⟨i1, hi1⟩
    step with thirds_loop_spec v o1 i1 (by scalar_tac) (by simp [ho1, hout, hi1]) as ⟨r, hr⟩
    have hk : v.val - i.val = (v.val - (i.val + 1)) + 1 := by scalar_tac
    have hqv : q'.val = i.val / 3 := by
      rw [hq', UScalar.cast_val_eq, hq]; apply Nat.mod_eq_of_lt
      have hl : i.val ≤ Usize.max := by scalar_tac
      have := usize_max_le
      show _ < 2 ^ 64
      omega
    rw [hr, ho1, hi1, hk, List.range'_succ]
    simp [nats, hqv]
  · simp only [WP.spec_ok]
    have : v.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by v.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem thirds_spec (v : Usize) :
    assign.thirds v ⦃ r => nats r.val = (List.range v.val).map (· / 3) ∧ r.length = v.val ⦄ := by
  unfold assign.thirds
  apply WP.spec_mono (thirds_loop_spec v (alloc.vec.Vec.new U64) 0#usize (by simp) (by simp))
  intro r hr
  have e : nats (alloc.vec.Vec.new U64).val = [] := rfl
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [e, h0, List.nil_append, Nat.sub_zero, ← List.range_eq_range'] at hr
  exact ⟨hr, by have := congrArg List.length hr; simpa [nats] using this⟩

/-- Every element of $\mathcal{F}(\mathbf{s}, \mathbf{r})$ is an element of $\mathbf{s}$. -/
theorem shuffle_mem {α : Type} (s : List α) (r : List Nat) : ∀ x ∈ JAM.Shuffle.shuffle s r, x ∈ s := by
  induction h : s.length generalizing s r with
  | zero =>
    have : s = [] := List.eq_nil_of_length_eq_zero h
    subst this; simp [Spec.Shuffle.shuffle_nil]
  | succ n ih =>
    have hne : s ≠ [] := by intro e; simp [e] at h
    intro x hx
    rw [Spec.Shuffle.shuffle_of_ne_nil s r hne] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact List.getElem_mem _
    · have hl : ((s.set (r.headD 0 % s.length) (s.getLast hne)).take (s.length - 1)).length = n := by
        simp [h]
      have := ih _ _ hl x hx
      have hm := List.mem_of_mem_take this
      rcases List.mem_or_eq_of_mem_set hm with h1 | h1
      · exact h1
      · rw [h1]; exact List.getLast_mem hne

/-- $\mathcal{F}$ commutes with mapping the elements. -/
theorem shuffle_map {α β : Type} (f : α → β) (s : List α) (r : List Nat) :
    JAM.Shuffle.shuffle (s.map f) r = (JAM.Shuffle.shuffle s r).map f := by
  induction h : s.length generalizing s r with
  | zero =>
    have : s = [] := List.eq_nil_of_length_eq_zero h
    subst this; simp [Spec.Shuffle.shuffle_nil]
  | succ n ih =>
    have hne : s ≠ [] := by intro e; simp [e] at h
    have hne' : s.map f ≠ [] := by simpa using hne
    rw [Spec.Shuffle.shuffle_of_ne_nil s r hne, Spec.Shuffle.shuffle_of_ne_nil _ r hne']
    simp only [List.length_map, List.getElem_map, List.map_cons]
    congr 1
    have hl : ((s.set (r.headD 0 % s.length) (s.getLast hne)).take (s.length - 1)).length = n := by
      simp [h]
    rw [← ih _ r.tail hl]
    congr 1
    rw [List.getLast_map, ← List.map_set, List.map_take]

@[simp] theorem cast_u64_u32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  have := u32_lt x; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega

theorem byteArr_to_slice (e : Std.Array U8 32#usize) : byteArr (Std.Array.to_slice e).val = ablob e := by
  simp [byteArr, ablob, Std.Array.to_slice]

/-- **$P(v, e, t)$** (jam-lean `permute`), for a Blake2b instance satisfying `HashRefines` and
    $t < 2^{32}$. -/
@[step] theorem permute_spec {H : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (params : jam_work.Params) (v : Usize) (e : Std.Array U8 32#usize) (t : U64) (ht : t.val < 2 ^ 32) :
    assign.permute hinst params v e t ⦃ r =>
      nats r.val = JAM.permute (paramsOf params) v.val (ablob e) t.val ⦄ := by
  unfold assign.permute
  rw [Spec.Reports.permute_eq]
  step as ⟨v1, hv1, hv1l⟩
  step as ⟨sl, hsl⟩
  step with Refines.JamShuffle.shuffle_hash_spec core.marker.CopyU64 hinst hH v1 sl
    (by rw [hsl]; simp [Std.Array.to_slice]; have := usize_max_le; scalar_tac) as ⟨s1, hs1⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨n, hn⟩
  have hnle : n.val ≤ t.val := by
    rw [hn, hi1]; exact le_trans (Nat.div_le_self _ _) (Nat.mod_le _ _)
  have hc : ∀ x ∈ (alloc.vec.Vec.deref s1).val, x.val + n.val ≤ U64.max := by
    intro x hx
    simp only [deref_val, hs1, Spec.Shuffle.shuffleHash_eq] at hx
    have hx' := shuffle_mem _ _ x hx
    have hxv : x.val ∈ nats v1.val := List.mem_map_of_mem hx'
    rw [hv1] at hxv
    obtain ⟨j, hj, hjx⟩ := List.mem_map.mp hxv
    have := List.mem_range.mp hj
    have : v.val ≤ Usize.max := by scalar_tac
    have := usize_max_le
    have : x.val ≤ 2 ^ 63 := by omega
    simp only [U64.max_eq] at *; omega
  step with rotate_spec _ n hc as ⟨r, hr⟩
  rw [hr, hn, hi1, hi, hi2, deref_val, hs1, Spec.Shuffle.shuffleHash_eq, Spec.Shuffle.shuffleHash_eq,
    hsl, byteArr_to_slice]
  simp only [nats, ← shuffle_map, hv1l]
  have := hv1; simp only [nats] at this
  rw [this, List.length_map, List.length_range]
  simp [paramsOf]

theorem blacklist_loop_spec (offenders : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hinv : SetInv octets32 offenders) (k : Slice (Std.Array U8 32#usize))
    (out : alloc.vec.Vec (Std.Array U8 32#usize)) (i : Usize) (hi : i.val ≤ k.length)
    (hout : out.length = i.val) :
    assign.blacklist_loop offenders k out i ⦃ r =>
      r.val.map octets32 = out.val.map octets32 ++
        JAM.blacklist (sortedSet octets32 offenders) ((k.val.drop i.val).map octets32) ⦄ := by
  unfold assign.blacklist_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    step with sortedSet_contains_spec _ octets32 octets32_keyRefines offenders a hinv as ⟨b, hb⟩
    have hcap : out.length < Usize.max := by have := k.property; scalar_tac
    rw [Spec.Reports.blacklist_eq]
    have hd : (k.val.drop i.val).map octets32 = octets32 a :: (k.val.drop (i.val + 1)).map octets32 := by
      rw [List.drop_eq_getElem_cons (l := k.val) (i := i.val) (by scalar_tac), ha]; rfl
    rw [hd, List.map_cons]
    split
    · rename_i hb1
      step as ⟨z, hz⟩
      step as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      step with blacklist_loop_spec offenders hinv k o1 i1 (by scalar_tac)
        (by simp [ho1, hout, hi1]) as ⟨r, hr⟩
      rw [hr, ho1, hi1, Spec.Reports.blacklist_eq, ← hb, hb1]
      simp [hz]
    · rename_i hb1
      step as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      step with blacklist_loop_spec offenders hinv k o1 i1 (by scalar_tac)
        (by simp [ho1, hout, hi1]) as ⟨r, hr⟩
      rw [hr, ho1, hi1, Spec.Reports.blacklist_eq, ← hb]
      simp [hb1]
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp [Spec.Reports.blacklist_eq]
termination_by k.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- $\Phi(\mathbf{k})$ (jam-lean `blacklist`). -/
@[step] theorem blacklist_spec (offenders : jam_collections.SortedSet (Std.Array U8 32#usize))
    (hinv : SetInv octets32 offenders) (k : Slice (Std.Array U8 32#usize)) :
    assign.blacklist offenders k ⦃ r =>
      r.val.map octets32 = JAM.blacklist (sortedSet octets32 offenders) (k.val.map octets32) ⦄ := by
  unfold assign.blacklist
  apply WP.spec_mono (blacklist_loop_spec offenders hinv k _ 0#usize (by simp) (by simp))
  intro r hr; simpa using hr

/-- A Rust `Assignments` agrees with jam-lean's. -/
def AssignAgrees (m : assign.Assignments) (a : JAM.Assignments) : Prop :=
  nats m.cores.val = a.cores ∧ m.keys.val.map octets32 = a.keys

/-- **$\mathbf{M}$** (jam-lean `assignments`). -/
@[step] theorem assignments_spec {H : Type} (hinst : jam_hash.Blake2b256 H) (hH : HashRefines hinst.hash256)
    (params : jam_work.Params) (i : ReportsInput) (g : JAM.RefineContext → Bool)
    (hinv : SetInv octets32 i.offenders) :
    assign.assignments hinst params i ⦃ m =>
      AssignAgrees m (JAM.assignments (paramsOf params) (reportsInput i g)) ⦄ := by
  unfold assign.assignments
  rw [Spec.Reports.assignments_eq]
  step as ⟨t, ht⟩
  step with permute_spec hinst hH params _ i.entropy2 t (by rw [ht, cast_u64_u32]; exact u32_lt _)
    as ⟨c, hc⟩
  step with blacklist_spec i.offenders hinv _ as ⟨k, hk⟩
  simp only [AssignAgrees, hc, hk, ht, cast_u64_u32, deref_val, reportsInput,
    alloc.vec.Vec.len_val, List.length_map]
  trivial

/-- **$\mathbf{M}^\ast$** (jam-lean `priorAssignments`). -/
@[step] theorem prior_assignments_spec {H : Type} (hinst : jam_hash.Blake2b256 H)
    (hH : HashRefines hinst.hash256) (params : jam_work.Params) (i : ReportsInput)
    (g : JAM.RefineContext → Bool) (hinv : SetInv octets32 i.offenders) :
    assign.prior_assignments hinst params i ⦃ m =>
      AssignAgrees m (JAM.priorAssignments (paramsOf params) (reportsInput i g)) ⦄ := by
  unfold assign.prior_assignments
  rw [Spec.Reports.priorAssignments_eq]
  step as ⟨r, hr⟩
  step as ⟨sl, hsl⟩
  have hsl' : sl.val = i.slot.val := by rw [hsl, cast_u64_u32]
  have hr' : r.val = params.rotation_period.val := by rw [hr, cast_u64_u32]
  have hs32 := u32_lt i.slot
  apply Aeneas.Std.WP.spec_bind (Pₘ := fun t : U64 => t.val = i.slot.val - params.rotation_period.val)
  · split
    · step as ⟨t, ht⟩
      rw [ht, hsl', hr']
    · rename_i h; simp only [WP.spec_ok]; simp only [UScalar.le_equiv] at h; simp; omega
  intro t ht
  step as ⟨e, he⟩
  step as ⟨q1, hq1⟩
  step as ⟨q2, hq2⟩
  have he' : e.val = params.epoch_len.val := by rw [he, cast_u64_u32]
  have htl : t.val < 2 ^ 32 := by omega
  split
  · rename_i hq
    have hq' : ((reportsInput i g).slot - (paramsOf params).rotationPeriod) / (paramsOf params).epochLen =
        (reportsInput i g).slot / (paramsOf params).epochLen := by
      show (i.slot.val - params.rotation_period.val) / params.epoch_len.val = i.slot.val / params.epoch_len.val
      rw [← ht, ← he', ← hsl', ← hq1, ← hq2, hq]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hq')]
    step with permute_spec hinst hH params _ i.entropy2 t htl as ⟨c, hc⟩
    step with blacklist_spec i.offenders hinv _ as ⟨k, hk⟩
    simp only [AssignAgrees, hc, hk, ht, deref_val, alloc.vec.Vec.len_val]
    exact ⟨by simp [reportsInput]; rfl, rfl⟩
  · rename_i hq
    have hq' : ¬ ((reportsInput i g).slot - (paramsOf params).rotationPeriod) / (paramsOf params).epochLen =
        (reportsInput i g).slot / (paramsOf params).epochLen := by
      show ¬ (i.slot.val - params.rotation_period.val) / params.epoch_len.val = i.slot.val / params.epoch_len.val
      rw [← ht, ← he', ← hsl', ← hq1, ← hq2]; intro e; exact hq (UScalar.eq_of_val_eq e)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hq')]
    step with permute_spec hinst hH params _ i.entropy3 t htl as ⟨c, hc⟩
    step with blacklist_spec i.offenders hinv _ as ⟨k, hk⟩
    simp only [AssignAgrees, hc, hk, ht, deref_val, alloc.vec.Vec.len_val]
    exact ⟨by simp [reportsInput]; rfl, rfl⟩

end Refines.JamReports
