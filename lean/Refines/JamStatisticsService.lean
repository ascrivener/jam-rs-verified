import Refines.JamStatistics
import Refines.JamCollections
import Bridge.JamWork
import Mathlib.Data.List.Nodup

/-! # Service statistics $\pi'_S$ (GP v0.8.1 §13.2): `service_stats` refines jam-lean's `serviceStats`

The proofs use jam-lean only through `Spec.Statistics.serviceStats_getElem?`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamStatistics

open jam_statistics Bridge Bridge.JamCollections Refines.JamCollections Spec.Collections

/-- The digests of service `s`. -/
def sd (s : Nat) (ds : List jam_codec.WorkDigest) : List jam_codec.WorkDigest :=
  ds.filter fun d => d.service.val = s

/-- A checked count and five checked sums. -/
def NDRes (o : Option (U64 × DigestTotals)) (n g i x z e : Nat) : Prop :=
  match o with
  | some (n', t) => n'.val = n ∧ DRes (some t) g i x z e
  | none => 2 ^ 64 ≤ n ∨ DRes none g i x z e

theorem sd_cons_eq (s : Nat) (d : jam_codec.WorkDigest) (ds : List jam_codec.WorkDigest)
    (h : d.service.val = s) : sd s (d :: ds) = d :: sd s ds := by simp [sd, h]

theorem sd_cons_ne (s : Nat) (d : jam_codec.WorkDigest) (ds : List jam_codec.WorkDigest)
    (h : d.service.val ≠ s) : sd s (d :: ds) = sd s ds := by simp [sd, h]

theorem add_service_digests_loop_spec (ds : Slice jam_codec.WorkDigest) (s : U32) (n : U64)
    (t : DigestTotals) (k : Usize) :
    add_service_digests_loop ds s n t k ⦃ o => NDRes o
      (n.val + (sd s.val (ds.val.drop k.val)).length)
      (t.gas_used.val + S fg (sd s.val (ds.val.drop k.val)))
      (t.imports.val + S fi (sd s.val (ds.val.drop k.val)))
      (t.xt_count.val + S fx (sd s.val (ds.val.drop k.val)))
      (t.xt_size.val + S fz (sd s.val (ds.val.drop k.val)))
      (t.exports.val + S fe (sd s.val (ds.val.drop k.val))) ⦄ := by
  unfold add_service_digests_loop
  simp only
  split
  · have hk : k.val < ds.val.length := by scalar_tac
    step as ⟨d, hd⟩
    subst hd
    rw [List.drop_eq_getElem_cons hk]
    split
    · rename_i hs
      have hs' : (ds.val[k.val]).service.val = s.val := by rw [hs]
      rw [sd_cons_eq _ _ _ hs']
      simp only [S, List.map_cons, List.sum_cons, List.length_cons]
      step with add_spec n 1#u64 as ⟨o, ho⟩
      cases o with
      | none => simp only [Sum64] at ho; simp only [WP.spec_ok, NDRes]; left; simp at ho; omega
      | some x =>
      simp only [Sum64] at ho; simp only
      step with add_digest_spec t _ as ⟨o1, ho1⟩
      cases o1 with
      | none => simp only [DRes] at ho1; simp only [WP.spec_ok, NDRes, DRes]; right; omega
      | some x1 =>
      simp only [DRes] at ho1; simp only
      step as ⟨k1, hk1⟩
      step with add_service_digests_loop_spec ds s x x1 k1 as ⟨r, hr⟩
      rw [hk1] at hr
      revert hr
      simp only [S] at *
      cases r with
      | none => simp only [NDRes, DRes]; omega
      | some p => obtain ⟨n', t'⟩ := p; simp only [NDRes, DRes]; omega
    · rename_i hs
      have hs' : (ds.val[k.val]).service.val ≠ s.val := by
        intro h; apply hs; exact UScalar.eq_of_val_eq h
      rw [sd_cons_ne _ _ _ hs']
      step as ⟨k1, hk1⟩
      step with add_service_digests_loop_spec ds s n t k1 as ⟨r, hr⟩
      rw [hk1] at hr; exact hr
  · have : ds.val.length ≤ k.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, NDRes, DRes, S, sd]
termination_by ds.length - k.val
decreasing_by all_goals scalar_tac

theorem add_service_digests_spec (n : U64) (t : DigestTotals) (ds : Slice jam_codec.WorkDigest) (s : U32) :
    add_service_digests n t ds s ⦃ o => NDRes o
      (n.val + (sd s.val ds.val).length) (t.gas_used.val + S fg (sd s.val ds.val))
      (t.imports.val + S fi (sd s.val ds.val)) (t.xt_count.val + S fx (sd s.val ds.val))
      (t.xt_size.val + S fz (sd s.val ds.val)) (t.exports.val + S fe (sd s.val ds.val)) ⦄ := by
  unfold add_service_digests
  simpa using add_service_digests_loop_spec ds s n t 0#usize

/-- The digests of service `s` over the reports `R`. -/
def SDs (s : Nat) (R : List jam_codec.WorkReport) : List jam_codec.WorkDigest :=
  R.flatMap fun r => sd s r.digests.val

theorem S_append {α : Type} (f : α → Nat) (a b : List α) : S f (a ++ b) = S f a + S f b := by
  simp [S]

theorem service_digests_loop_spec (incoming : Slice jam_codec.WorkReport) (s : U32) (n : U64)
    (t : DigestTotals) (i : Usize) :
    service_digests_loop incoming s n t i ⦃ o => NDRes o
      (n.val + (SDs s.val (incoming.val.drop i.val)).length)
      (t.gas_used.val + S fg (SDs s.val (incoming.val.drop i.val)))
      (t.imports.val + S fi (SDs s.val (incoming.val.drop i.val)))
      (t.xt_count.val + S fx (SDs s.val (incoming.val.drop i.val)))
      (t.xt_size.val + S fz (SDs s.val (incoming.val.drop i.val)))
      (t.exports.val + S fe (SDs s.val (incoming.val.drop i.val))) ⦄ := by
  unfold service_digests_loop
  simp only
  split
  · have hi : i.val < incoming.val.length := by scalar_tac
    step as ⟨r, hr⟩
    subst hr
    rw [List.drop_eq_getElem_cons hi]
    simp only [SDs, List.flatMap_cons, S_append, List.length_append]
    step with add_service_digests_spec n t _ s as ⟨o, ho⟩
    rw [deref_val] at ho
    cases o with
    | none =>
      simp only [NDRes, DRes] at ho
      simp only [WP.spec_ok, NDRes, DRes]
      omega
    | some p =>
    obtain ⟨n2, t2⟩ := p
    simp only [NDRes, DRes] at ho
    simp only
    step as ⟨i2, hi2⟩
    step with service_digests_loop_spec incoming s n2 t2 i2 as ⟨r, hr⟩
    rw [hi2] at hr
    revert hr
    simp only [SDs] at *
    cases r with
    | none => simp only [NDRes, DRes]; omega
    | some p => obtain ⟨n', t'⟩ := p; simp only [NDRes, DRes]; omega
  · have : incoming.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, NDRes, DRes, S, SDs]
termination_by incoming.length - i.val
decreasing_by all_goals scalar_tac

theorem service_digests_spec (incoming : Slice jam_codec.WorkReport) (s : U32) :
    service_digests incoming s ⦃ o => NDRes o
      (SDs s.val incoming.val).length (S fg (SDs s.val incoming.val)) (S fi (SDs s.val incoming.val))
      (S fx (SDs s.val incoming.val)) (S fz (SDs s.val incoming.val)) (S fe (SDs s.val incoming.val)) ⦄ := by
  unfold service_digests DigestTotals.Insts.CoreDefaultDefault.default
  step*
  apply WP.spec_mono (service_digests_loop_spec incoming s 0#u64 _ 0#usize)
  intro o ho
  have h0 : (core.default.DefaultU64.default).val = 0 := rfl
  simp only [List.drop_zero, h0, Nat.zero_add, UScalar.ofNatCore_val_eq] at ho
  exact ho

/-- The preimages of service `s`. -/
def sp (s : Nat) (ps : List jam_codec.Preimage) : List jam_codec.Preimage := ps.filter fun p => p.requester.val = s

/-- Two checked sums. -/
def PRes (o : Option (U64 × U64)) (c z : Nat) : Prop :=
  match o with
  | some (c', z') => c'.val = c ∧ z'.val = z
  | none => 2 ^ 64 ≤ c ∨ 2 ^ 64 ≤ z

theorem provision_loop_spec (pre : Slice jam_codec.Preimage) (s : U32) (c z : U64) (i : Usize) :
    provision_loop pre s c z i ⦃ o => PRes o (c.val + (sp s.val (pre.val.drop i.val)).length)
      (z.val + S (fun p => p.blob.val.length) (sp s.val (pre.val.drop i.val))) ⦄ := by
  unfold provision_loop
  simp only
  split
  · have hi : i.val < pre.val.length := by scalar_tac
    step as ⟨p, hp⟩
    subst hp
    rw [List.drop_eq_getElem_cons hi]
    split
    · rename_i hs
      have hs' : (pre.val[i.val]).requester.val = s.val := by rw [hs]
      simp only [sp, List.filter_cons, hs', decide_true, ↓reduceIte, List.length_cons, S,
        List.map_cons, List.sum_cons]
      step with add_spec c 1#u64 as ⟨o, ho⟩
      cases o with
      | none => simp only [Sum64] at ho; simp only [WP.spec_ok, PRes]; left; simp at ho; omega
      | some x =>
      simp only [Sum64] at ho; simp only
      step as ⟨i3, hi3⟩
      step with add_spec z i3 as ⟨o1, ho1⟩
      have hi3' : i3.val = (pre.val[i.val]).blob.val.length := by
        rw [hi3, cast_usize_u64_val]; simp
      cases o1 with
      | none => simp only [Sum64] at ho1; simp only [WP.spec_ok, PRes]; right; omega
      | some x1 =>
      simp only [Sum64] at ho1; simp only
      step as ⟨i4, hi4⟩
      step with provision_loop_spec pre s x x1 i4 as ⟨r, hr⟩
      rw [hi4] at hr
      revert hr
      simp only [sp, S] at *
      cases r with
      | none => simp only [PRes]; omega
      | some q => obtain ⟨c', z'⟩ := q; simp only [PRes]; omega
    · rename_i hs
      have hs' : (pre.val[i.val]).requester.val ≠ s.val := by
        intro h; apply hs; exact UScalar.eq_of_val_eq h
      have : sp s.val (pre.val[i.val] :: pre.val.drop (i.val + 1)) = sp s.val (pre.val.drop (i.val + 1)) := by
        simp only [sp, List.filter_cons, hs', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [this]
      step as ⟨i2, hi2⟩
      step with provision_loop_spec pre s c z i2 as ⟨r, hr⟩
      rw [hi2] at hr; exact hr
  · have : pre.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, PRes, S, sp]
termination_by pre.length - i.val
decreasing_by all_goals scalar_tac

theorem provision_spec (pre : Slice jam_codec.Preimage) (s : U32) :
    provision pre s ⦃ o => PRes o (sp s.val pre.val).length
      (S (fun p => p.blob.val.length) (sp s.val pre.val)) ⦄ := by
  unfold provision
  simpa using provision_loop_spec pre s 0#u64 0#u64 0#usize

/-- jam-lean's $\mathbf{S}[s]$ on the bridged entries, as three naturals. -/
def accNat (acc : List jam_work.AccStat) (s : Nat) : Nat × Nat × Nat :=
  ((acc.map Bridge.Work.accStatOf).lookup s).getD (0, 0, 0)

theorem acc_of_loop_spec (acc : Slice jam_work.AccStat) (s : U32) (i : Usize) :
    acc_of_loop acc s i ⦃ r => (r.1.val, r.2.1.val, r.2.2.val) = accNat (acc.val.drop i.val) s.val ⦄ := by
  unfold acc_of_loop
  simp only
  split
  · have hi : i.val < acc.val.length := by scalar_tac
    step as ⟨a, ha⟩
    subst ha
    rw [List.drop_eq_getElem_cons hi]
    split
    · rename_i hs
      step*
      simp only [accNat, List.map_cons, List.lookup_cons, Bridge.Work.accStatOf]
      have : (s.val == (acc.val[i.val]).service.val) = true := by rw [hs]; simp
      simp only [this, Option.getD_some]
      rw [i2_post]; simp only [UScalar.cast_val_eq, UScalarTy.numBits, Prod.mk.injEq, and_true]; scalar_tac
    · rename_i hs
      step as ⟨i2, hi2⟩
      step with acc_of_loop_spec acc s i2 as ⟨r, hr⟩
      rw [hr, hi2]
      simp only [accNat, List.map_cons, List.lookup_cons, Bridge.Work.accStatOf]
      have : (s.val == (acc.val[i.val]).service.val) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply hs; exact UScalar.eq_of_val_eq h.symm
      simp only [this]
  · have : acc.val.length ≤ i.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this, accNat]
termination_by acc.length - i.val
decreasing_by all_goals scalar_tac

/-- Service `s`'s record, from the Rust inputs. -/
def recRust (inc : List jam_codec.WorkReport) (pre : List jam_codec.Preimage) (acc : List jam_work.AccStat)
    (s : Nat) : JAM.ServiceRecord where
  provided := ((sp s pre).length, S (fun p => p.blob.val.length) (sp s pre))
  refinement := ((SDs s inc).length, S fg (SDs s inc))
  imports := S fi (SDs s inc)
  xtCount := S fx (SDs s inc)
  xtSize := S fz (SDs s inc)
  exports := S fe (SDs s inc)
  accumulation := accNat acc s

/-- A record, or `none` exactly when jam-lean's does not fit. -/
def SRec (o : Option ServiceRecord) (r : JAM.ServiceRecord) : Prop :=
  match o with
  | some x => srec x = r
  | none => ¬ SFits r

theorem srec_fits (x : ServiceRecord) : SFits (srec x) := by
  simp only [SFits, srec]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac

theorem service_record_spec (inc : Slice jam_codec.WorkReport) (pre : Slice jam_codec.Preimage)
    (acc : Slice jam_work.AccStat) (s : U32) :
    service_record inc pre acc s ⦃ o => SRec o (recRust inc.val pre.val acc.val s.val) ⦄ := by
  unfold service_record
  step with provision_spec pre s as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [PRes] at ho
    simp only [WP.spec_ok, SRec, SFits, recRust]
    omega
  | some p =>
  obtain ⟨pc, pz⟩ := p
  simp only [PRes] at ho
  simp only
  step with service_digests_spec inc s as ⟨o1, ho1⟩
  cases o1 with
  | none =>
    simp only [NDRes, DRes] at ho1
    simp only [WP.spec_ok, SRec, SFits, recRust]
    omega
  | some p =>
  obtain ⟨n, t⟩ := p
  simp only [NDRes, DRes] at ho1
  simp only
  apply Aeneas.Std.WP.spec_bind (acc_of_loop_spec acc s 0#usize)
  rintro ⟨an, atr, ag⟩ ha
  have hz : (0#usize : Usize).val = 0 := rfl
  rw [hz, List.drop_zero] at ha
  obtain ⟨h1, h2⟩ := ho
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := ho1
  simp [SRec, srec, recRust, ← ha, h1, h2, h3, h4, h5, h6, h7, h8]

/-! ## The active services and the map -/

/-- Distinct `u32` values number at most $2^{32}$. -/
theorem length_le_of_asc_u32 {γ : Type} (l : List γ) (f : γ → U32) (h : Asc (l.map fun x => u32Nat (f x))) :
    l.length ≤ 2 ^ 32 := by
  have hn := asc_nodup h
  have hs : (l.map fun x => u32Nat (f x)) ⊆ List.range (2 ^ 32) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (by simp only [u32Nat]; scalar_tac)
  have := List.Nodup.length_le_of_subset hn hs
  simpa using this

abbrev NSet := jam_collections.SortedSet U32

theorem mem_u32_sortedSet (s : NSet) (a : Nat) :
    a ∈ sortedSet u32Nat s ↔ a ∈ s.val.map u32Nat := by
  unfold sortedSet; rw [Std.ExtTreeSet.mem_ofList, List.contains_iff_mem]

/-- One insertion into a set of services, by membership (`h64` gives the room). -/
theorem insert_u32_spec (h64 : 2 ^ 32 < Usize.max) (s : NSet) (k : U32) (h : SetInv u32Nat s) :
    jam_collections.SortedSet.insert jam_collections.U32.Insts.Jam_collectionsKey s k ⦃ s' =>
      SetInv u32Nat s' ∧ ∀ a, a ∈ s'.val.map u32Nat ↔ a = k.val ∨ a ∈ s.val.map u32Nat ⦄ := by
  have hlen : s.val.length < Usize.max := by
    have := length_le_of_asc_u32 s.val id h; omega
  apply WP.spec_mono (sortedSet_insert_spec _ u32Nat u32_keyRefines s k h hlen)
  rintro s' ⟨h1, h2⟩
  refine ⟨h2, fun a => ?_⟩
  rw [← mem_u32_sortedSet, ← mem_u32_sortedSet, h1, Std.ExtTreeSet.mem_insert]
  simp only [u32Nat]
  constructor
  · rintro (hc | hm)
    · exact Or.inl (Std.LawfulEqCmp.eq_of_compare hc).symm
    · exact Or.inr hm
  · rintro (rfl | hm)
    · exact Or.inl Std.ReflCmp.compare_self
    · exact Or.inr hm

theorem insert_digest_services_loop_spec (h64 : 2 ^ 32 < Usize.max) (ds : Slice jam_codec.WorkDigest)
    (set : NSet) (k : Usize) (h : SetInv u32Nat set) :
    insert_digest_services_loop ds set k ⦃ s' => SetInv u32Nat s' ∧ ∀ a, a ∈ s'.val.map u32Nat ↔
      a ∈ set.val.map u32Nat ∨ a ∈ (ds.val.drop k.val).map (·.service.val) ⦄ := by
  unfold insert_digest_services_loop
  simp only
  split
  · have hk : k.val < ds.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step with insert_u32_spec h64 set d.service h as ⟨s1, h1, h2⟩
    step as ⟨k1, hk1⟩
    step with insert_digest_services_loop_spec h64 ds s1 k1 h1 as ⟨r, hr, hr'⟩
    refine ⟨hr, fun a => ?_⟩
    rw [hr', h2, hk1, List.drop_eq_getElem_cons hk, ← hd]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · have : ds.val.length ≤ k.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨h, fun a => ?_⟩
    simp [List.drop_eq_nil_of_le this]
termination_by ds.length - k.val
decreasing_by scalar_decr_tac

/-- The services of all digests of the reports `R`. -/
def digServ (R : List jam_codec.WorkReport) : List Nat :=
  (R.flatMap fun r => r.digests.val).map (·.service.val)

theorem active_loop0_spec (h64 : 2 ^ 32 < Usize.max) (inc : Slice jam_codec.WorkReport) (set : NSet)
    (i : Usize) (h : SetInv u32Nat set) :
    active_services_loop0 inc set i ⦃ s' => SetInv u32Nat s' ∧ ∀ a, a ∈ s'.val.map u32Nat ↔
      a ∈ set.val.map u32Nat ∨ a ∈ digServ (inc.val.drop i.val) ⦄ := by
  unfold active_services_loop0
  simp only
  split
  · have hi : i.val < inc.val.length := by scalar_tac
    step as ⟨r, hr⟩
    step with insert_digest_services_loop_spec h64 (alloc.vec.Vec.deref r.digests) set 0#usize h
      as ⟨s1, h1, h2⟩
    step as ⟨i2, hi2⟩
    step with active_loop0_spec h64 inc s1 i2 h1 as ⟨q, hq, hq'⟩
    refine ⟨hq, fun a => ?_⟩
    rw [hq', h2, hi2, List.drop_eq_getElem_cons hi, ← hr]
    simp only [digServ, List.flatMap_cons, List.map_append, List.mem_append, deref_val, List.drop_zero]
    tauto
  · have : inc.val.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨h, fun a => ?_⟩
    simp [List.drop_eq_nil_of_le this, digServ]
termination_by inc.length - i.val
decreasing_by scalar_decr_tac

theorem active_loop1_spec (h64 : 2 ^ 32 < Usize.max) (pre : Slice jam_codec.Preimage) (set : NSet)
    (j : Usize) (h : SetInv u32Nat set) :
    active_services_loop1 pre set j ⦃ s' => SetInv u32Nat s' ∧ ∀ a, a ∈ s'.val.map u32Nat ↔
      a ∈ set.val.map u32Nat ∨ a ∈ (pre.val.drop j.val).map (·.requester.val) ⦄ := by
  unfold active_services_loop1
  simp only
  split
  · have hj : j.val < pre.val.length := by scalar_tac
    step as ⟨p, hp⟩
    step with insert_u32_spec h64 set p.requester h as ⟨s1, h1, h2⟩
    step as ⟨j1, hj1⟩
    step with active_loop1_spec h64 pre s1 j1 h1 as ⟨r, hr, hr'⟩
    refine ⟨hr, fun a => ?_⟩
    rw [hr', h2, hj1, List.drop_eq_getElem_cons hj, ← hp]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · have : pre.val.length ≤ j.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨h, fun a => ?_⟩
    simp [List.drop_eq_nil_of_le this]
termination_by pre.length - j.val
decreasing_by scalar_decr_tac

theorem active_loop2_spec (h64 : 2 ^ 32 < Usize.max) (acc : Slice jam_work.AccStat) (set : NSet)
    (k : Usize) (h : SetInv u32Nat set) :
    active_services_loop2 acc set k ⦃ s' => SetInv u32Nat s' ∧ ∀ a, a ∈ s'.val.map u32Nat ↔
      a ∈ set.val.map u32Nat ∨ a ∈ (acc.val.drop k.val).map (·.service.val) ⦄ := by
  unfold active_services_loop2
  simp only
  split
  · have hk : k.val < acc.val.length := by scalar_tac
    step as ⟨p, hp⟩
    step with insert_u32_spec h64 set p.service h as ⟨s1, h1, h2⟩
    step as ⟨k1, hk1⟩
    step with active_loop2_spec h64 acc s1 k1 h1 as ⟨r, hr, hr'⟩
    refine ⟨hr, fun a => ?_⟩
    rw [hr', h2, hk1, List.drop_eq_getElem_cons hk, ← hp]
    simp only [List.map_cons, List.mem_cons]
    tauto
  · have : acc.val.length ≤ k.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨h, fun a => ?_⟩
    simp [List.drop_eq_nil_of_le this]
termination_by acc.length - k.val
decreasing_by scalar_decr_tac

/-- The active services, as naturals. -/
def actList (inc : List jam_codec.WorkReport) (pre : List jam_codec.Preimage) (acc : List jam_work.AccStat) :
    List Nat :=
  digServ inc ++ pre.map (·.requester.val) ++ acc.map (·.service.val)

theorem active_services_spec (h64 : 2 ^ 32 < Usize.max) (inc : Slice jam_codec.WorkReport)
    (pre : Slice jam_codec.Preimage) (acc : Slice jam_work.AccStat) :
    active_services inc pre acc ⦃ s => SetInv u32Nat s ∧
      ∀ a, a ∈ s.val.map u32Nat ↔ a ∈ actList inc.val pre.val acc.val ⦄ := by
  unfold active_services
  step with sortedSet_empty_spec _ u32Nat as ⟨e, he1, he2⟩
  have hev : e.val.map u32Nat = [] := by
    have := congrArg Std.ExtTreeSet.toList he1
    rw [sortedSet_toList _ _ he2] at this
    have h0 : (∅ : Std.ExtTreeSet Nat compare).toList = [] := Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl
    rw [h0] at this; exact this
  step with active_loop0_spec h64 inc e 0#usize he2 as ⟨s1, h1, h2⟩
  step with active_loop1_spec h64 pre s1 0#usize h1 as ⟨s2, h3, h4⟩
  step with active_loop2_spec h64 acc s2 0#usize h3 as ⟨s3, h5, h6⟩
  refine ⟨h5, fun a => ?_⟩
  have hz : (0#usize : Usize).val = 0 := rfl
  rw [h6, h4, h2, hev]
  simp only [hz, List.drop_zero, actList, List.mem_append, List.not_mem_nil, false_or]

theorem nat_compare_eq (a b : Nat) : compare a b = .eq ↔ a = b := Std.compare_eq_iff_eq

theorem service_stats_loop_spec (h64 : 2 ^ 32 < Usize.max) (inc : Slice jam_codec.WorkReport)
    (pre : Slice jam_codec.Preimage) (acc : Slice jam_work.AccStat) (keys : Slice U32)
    (m : jam_collections.SortedMap U32 ServiceRecord) (i : Usize) (hi : i.val ≤ keys.length)
    (hm : MapInv u32Nat m)
    (hget : ∀ k, (sortedMap u32Nat srec m)[k]? =
      if k ∈ (keys.val.take i.val).map u32Nat then some (recRust inc.val pre.val acc.val k) else none) :
    service_stats_loop inc pre acc keys m i ⦃ o =>
      match o with
      | some m' => MapInv u32Nat m' ∧ ∀ k, (sortedMap u32Nat srec m')[k]? =
          if k ∈ keys.val.map u32Nat then some (recRust inc.val pre.val acc.val k) else none
      | none => ∃ k ∈ keys.val.map u32Nat, ¬ SFits (recRust inc.val pre.val acc.val k) ⦄ := by
  unfold service_stats_loop
  simp only
  split
  · have hlt : i.val < keys.val.length := by scalar_tac
    step as ⟨k, hk⟩
    have htake : keys.val.take (i.val + 1) = keys.val.take i.val ++ [k] := by
      rw [List.take_succ_eq_append_getElem hlt, hk]
    step with service_record_spec inc pre acc k as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [SRec] at ho
      simp only [WP.spec_ok]
      exact ⟨k.val, List.mem_map.mpr ⟨k, by rw [hk]; exact List.getElem_mem _, rfl⟩, ho⟩
    | some x =>
    simp only [SRec] at ho
    simp only
    have hlen : m.val.length < Usize.max := by
      have := length_le_of_asc_u32 m.val (·.key) hm; omega
    step with sortedMap_insert_spec _ u32Nat srec u32_keyRefines m k x hm hlen as ⟨m1, h1, h2⟩
    step as ⟨i3, hi3⟩
    step with service_stats_loop_spec h64 inc pre acc keys m1 i3 (by scalar_tac) h2 (by
      intro a
      rw [h1, Std.ExtTreeMap.getElem?_insert, hget, hi3, htake]
      simp only [List.map_append, List.mem_append, nat_compare_eq, u32Nat, List.map_cons, List.map_nil,
        List.mem_singleton, ho]
      by_cases hka : k.val = a
      · subst hka; simp
      · have : ¬ a = k.val := fun h => hka h.symm
        simp [hka, this]) as ⟨r, hr⟩
    exact hr
  · have : keys.val.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hm, fun a => ?_⟩
    rw [hget, List.take_of_length_le this]
termination_by keys.length - i.val
decreasing_by scalar_decr_tac

/-- The result of `service_stats`: jam-lean's map with the invariant, or `none` exactly when some
    record of jam-lean's map does not fit. -/
def SResM (o : Option (jam_collections.SortedMap U32 ServiceRecord))
    (J : Std.ExtTreeMap Nat JAM.ServiceRecord) : Prop :=
  match o with
  | some m => sortedMap u32Nat srec m = J ∧ MapInv u32Nat m
  | none => ¬ ∀ (s : Nat) (r : JAM.ServiceRecord), J[s]? = some r → SFits r

theorem filter_map_comm {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).filter p = (l.filter (p ∘ f)).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p (f a) <;> simp [List.filter_cons, h, ih]

theorem digests_bridge (inc : List jam_codec.WorkReport) (s : Nat) :
    ((inc.map workReport).flatMap (·.digests)).filter (·.service == s) = (SDs s inc).map workDigest := by
  induction inc with
  | nil => rfl
  | cons r R ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filter_append, ih, SDs, List.map_append]
    congr 1
    simp only [workReport, sd, filter_map_comm]
    first
      | done
      | congr 1

theorem preimages_bridge (pre : List jam_codec.Preimage) (s : Nat) :
    (pre.map preimage).filter (·.1 == s) = (sp s pre).map preimage := by
  rw [filter_map_comm]; simp only [sp]
  first
    | done
    | congr 1

theorem S_map {α β : Type} (f : α → β) (g : β → Nat) (l : List α) :
    ((l.map f).map g).sum = S (g ∘ f) l := by simp [S, List.map_map]

theorem servRec_bridge (inc : List jam_codec.WorkReport) (pre : List jam_codec.Preimage)
    (acc : List jam_work.AccStat) (s : Nat) :
    Spec.Statistics.servRec (inc.map workReport) (pre.map preimage) (acc.map Bridge.Work.accStatOf) s =
      recRust inc pre acc s := by
  unfold Spec.Statistics.servRec recRust
  simp only [digests_bridge, preimages_bridge, List.length_map, S_map]
  simp [Function.comp_def, preimage, bytes, workDigest, accNat]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem active_bridge (inc : List jam_codec.WorkReport) (pre : List jam_codec.Preimage)
    (acc : List jam_work.AccStat) (k : Nat) :
    k ∈ ((inc.map workReport).flatMap (·.digests)).map (·.service) ++ (pre.map preimage).map (·.1) ++
      (acc.map Bridge.Work.accStatOf).map (·.1) ↔ k ∈ actList inc pre acc := by
  simp [actList, digServ, workReport, workDigest, preimage, Bridge.Work.accStatOf, List.mem_flatMap]
  apply or_congr_left
  constructor
  · rintro ⟨a, ha, x, hx, rfl⟩; exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
  · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩; exact ⟨a, ha, x, hx, rfl⟩

/-- **$\pi'_S$** (GP v0.8.1 §13.2): the Rust `service_stats` returns, without panicking, jam-lean's
    `serviceStats` of the bridged inputs (with the map invariant), or `none` exactly when a field of
    some record of jam-lean's result is $2^{64}$ or more. `h64`: the project's 64-bit hypothesis,
    which bounds the at most $2^{32}$ distinct services below `usize::MAX`. -/
theorem service_stats_spec (h64 : 2 ^ 32 < Usize.max) (inc : Slice jam_codec.WorkReport)
    (pre : Slice jam_codec.Preimage) (acc : Slice jam_work.AccStat) :
    service_stats inc pre acc ⦃ o => SResM o
      (JAM.serviceStats (inc.val.map workReport) (pre.val.map preimage)
        (acc.val.map Bridge.Work.accStatOf)) ⦄ := by
  unfold service_stats
  step with active_services_spec h64 inc pre acc as ⟨act, hA1, hA2⟩
  simp only [jam_collections.SortedSet.as_slice, bind_tc_ok, bind_ok]
  step with sortedMap_empty_spec _ u32Nat srec as ⟨m0, hm1, hm2⟩
  have hdv : (alloc.vec.Vec.deref act).val = act.val := by simp [alloc.vec.Vec.deref]
  apply WP.spec_mono (service_stats_loop_spec h64 inc pre acc (alloc.vec.Vec.deref act) m0 0#usize
    (by simp) hm2 (by intro k; rw [hm1, Std.ExtTreeMap.getElem?_empty]; simp))
  intro o ho
  rw [hdv] at ho
  have hJ : ∀ k, (JAM.serviceStats (inc.val.map workReport) (pre.val.map preimage)
      (acc.val.map Bridge.Work.accStatOf))[k]? =
      if k ∈ act.val.map u32Nat then some (recRust inc.val pre.val acc.val k) else none := by
    intro k
    rw [Spec.Statistics.serviceStats_getElem?, servRec_bridge]
    by_cases h : k ∈ actList inc.val pre.val acc.val
    · rw [if_pos ((active_bridge _ _ _ k).mpr h), if_pos ((hA2 k).mpr h)]
    · rw [if_neg (fun h' => h ((active_bridge _ _ _ k).mp h')), if_neg (fun h' => h ((hA2 k).mp h'))]
  cases o with
  | some m =>
    obtain ⟨hinv, hget⟩ := ho
    refine ⟨Std.ExtTreeMap.ext_getElem? fun k => ?_, hinv⟩
    rw [hget, hJ]
  | none =>
    obtain ⟨k, hk, hfit⟩ := ho
    simp only [SResM]
    intro hall
    apply hfit
    apply hall k
    rw [hJ, if_pos hk]

end Refines.JamStatistics
