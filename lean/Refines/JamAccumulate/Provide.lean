import Refines.JamAccumulate.Account
import Spec.JamAccumulate.Rest
import Spec.JamAccumulate.ProvideInv
import Refines.JamHash.Blake2b

/-! # `provide` (Ω_♈) proved equal to jam-lean's

The provisions are a `Vec<Provision>` kept strictly ascending in jam-lean's order on
$\mathbb{N}_S \times \mathbb{B}$ (by service, then lexicographically by blob), read through `sortedSet`
under the ofList exception. `prov_lt` is that order, `prov_find` the position of a provision, and the
insert at that position is `Std.ExtTreeSet.insert`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections
  Bridge.Account Spec.Collections

/-! ## The order -/

theorem u8_compare (a b : U8) : compare (UInt8.ofNat a.val) (UInt8.ofNat b.val) = compare a.val b.val := by
  have ha := a.hBounds; have hb := b.hBounds
  simp only [UScalarTy.numBits] at ha hb
  have e1 : (UInt8.ofNat a.val).toNat = a.val := by first | simp | (simp; omega)
  have e2 : (UInt8.ofNat b.val).toNat = b.val := by first | simp | (simp; omega)
  show compareOfLessAndEq _ _ = compareOfLessAndEq _ _
  unfold compareOfLessAndEq
  have hlt : (UInt8.ofNat a.val < UInt8.ofNat b.val) ↔ a.val < b.val := by
    rw [UInt8.lt_iff_toNat_lt, e1, e2]
  have heq : (UInt8.ofNat a.val = UInt8.ofNat b.val) ↔ a.val = b.val := by
    rw [← UInt8.toNat_inj, e1, e2]
  by_cases h1 : a.val < b.val
  · simp [h1, hlt.mpr h1]
  · have h1' : ¬ (UInt8.ofNat a.val < UInt8.ofNat b.val) := fun h => h1 (hlt.mp h)
    by_cases h2 : a.val = b.val
    · simp [h2, h1']
    · simp [h1, h2, h1', show ¬ (UInt8.ofNat a.val = UInt8.ofNat b.val) from fun h => h2 (heq.mp h)]

/-- jam-lean's order on provisions: by service, then by blob. -/
theorem prov_compare_eq (p q : Nat × List UInt8) : compare p q = (compare p.1 q.1).then (compare p.2 q.2) := rfl

theorem prov_lt_loop_spec (b b2 : Slice U8) (n i : Usize)
    (hn : n.val = min b.val.length b2.val.length) (hi : i.val ≤ n.val) :
    host.accumulate.prov_lt_loop b b2 n i ⦃ r =>
      r = decide (compare ((sbytes b).drop i.val) ((sbytes b2).drop i.val) = .lt) ⦄ := by
  unfold host.accumulate.prov_lt_loop
  split
  · rename_i hin
    have h1 : i.val < b.val.length := by have := Nat.min_le_left b.val.length b2.val.length; scalar_tac
    have h2 : i.val < b2.val.length := by have := Nat.min_le_right b.val.length b2.val.length; scalar_tac
    have hd1 : (sbytes b).drop i.val = UInt8.ofNat b.val[i.val].val :: (sbytes b).drop (i.val + 1) := by
      unfold sbytes; rw [List.drop_eq_getElem_cons (by simpa using h1), List.getElem_map]
    have hd2 : (sbytes b2).drop i.val = UInt8.ofNat b2.val[i.val].val :: (sbytes b2).drop (i.val + 1) := by
      unfold sbytes; rw [List.drop_eq_getElem_cons (by simpa using h2), List.getElem_map]
    step as ⟨x1, hx1⟩
    step as ⟨x2, hx2⟩
    rw [hd1, hd2, List.compare_cons_cons, u8_compare, ← hx1, ← hx2]
    split
    · rename_i hne
      have hv : x1.val ≠ x2.val := fun h => by simp_all [UScalar.eq_of_val_eq h]
      simp only [WP.spec_ok]
      rcases Nat.lt_or_gt_of_ne hv with hl | hl
      · have : compare x1.val x2.val = .lt := Nat.compare_eq_lt.mpr hl
        simp [this, hl]
      · have : compare x1.val x2.val = .gt := Nat.compare_eq_gt.mpr hl
        simp [this]; scalar_tac
    · rename_i heq
      have hxe : x1 = x2 := UScalar.eq_of_val_eq (by simpa using heq)
      rw [hxe, Nat.compare_eq_eq.mpr rfl]
      step as ⟨i3, hi3⟩
      have := prov_lt_loop_spec b b2 n i3 hn (by scalar_tac)
      rw [hi3] at this
      exact this
  · rename_i hge
    have hin : i.val = n.val := by scalar_tac
    have hlen : (Slice.len b < Slice.len b2) ↔ b.val.length < b2.val.length := by
      simp only [Slice.len]; scalar_tac
    simp only [WP.spec_ok, decide_eq_decide, hlen]
    have hl1 : (sbytes b).length = b.val.length := by simp [sbytes]
    have hl2 : (sbytes b2).length = b2.val.length := by simp [sbytes]
    rcases Nat.lt_trichotomy b.val.length b2.val.length with h | h | h
    · rw [List.drop_eq_nil_of_le (by omega : (sbytes b).length ≤ i.val),
        List.drop_eq_getElem_cons (by omega : i.val < (sbytes b2).length)]
      simp [h]
    · rw [List.drop_eq_nil_of_le (by omega : (sbytes b).length ≤ i.val),
        List.drop_eq_nil_of_le (by omega : (sbytes b2).length ≤ i.val)]
      simp [h]
    · rw [List.drop_eq_nil_of_le (by omega : (sbytes b2).length ≤ i.val),
        List.drop_eq_getElem_cons (by omega : i.val < (sbytes b).length)]
      simp; omega
termination_by n.val - i.val
decreasing_by scalar_decr_tac

/-- `prov_lt` is jam-lean's strict order on provisions. -/
theorem prov_lt_spec (s s2 : U32) (b b2 : Slice U8) :
    host.accumulate.prov_lt s b s2 b2 ⦃ r =>
      r = decide (compare ((s.val, sbytes b) : Nat × List UInt8) (s2.val, sbytes b2) = .lt) ⦄ := by
  unfold host.accumulate.prov_lt
  rw [prov_compare_eq]
  split
  · rename_i hne
    have hv : s.val ≠ s2.val := fun h => by simp_all [UScalar.eq_of_val_eq h]
    simp only [WP.spec_ok]
    rcases Nat.lt_or_gt_of_ne hv with hl | hl
    · have : compare s.val s2.val = .lt := Nat.compare_eq_lt.mpr hl
      simp [this]; scalar_tac
    · have : compare s.val s2.val = .gt := Nat.compare_eq_gt.mpr hl
      simp [this]; scalar_tac
  · rename_i heq
    have hse : s = s2 := UScalar.eq_of_val_eq (by simpa using heq)
    subst hse
    rw [Nat.compare_eq_eq.mpr rfl]
    step with (show (if Slice.len b < Slice.len b2 then ok (Slice.len b) else ok (Slice.len b2)) ⦃ n =>
        n.val = min b.val.length b2.val.length ⦄ from by
      split <;> simp only [WP.spec_ok, Slice.len] <;> scalar_tac) as ⟨n, hn⟩
    have := prov_lt_loop_spec b b2 n 0#usize hn (by simp)
    exact this

/-! ## Finding and inserting a provision -/

theorem prov_find_loop_spec (p : Slice ctx.Provision) (s : U32) (b : Slice U8) (i : Usize)
    (h : Asc (p.val.map provOf)) (hi : i.val ≤ p.val.length)
    (hlo : ∀ j (hj : j < p.val.length), j < i.val → compare (provOf p.val[j]) (s.val, sbytes b) = .lt) :
    host.accumulate.prov_find_loop p s b i ⦃ r => Found provOf (s.val, sbytes b) p.val r ⦄ := by
  unfold host.accumulate.prov_find_loop
  dsimp only
  split
  · rename_i hin
    have hil : i.val < p.val.length := by scalar_tac
    step as ⟨q, hq⟩
    have hpq : provOf q = (q.service.val, sbytes (alloc.vec.Vec.deref q.blob)) := by
      rw [Refines.JamAccount.sbytes_deref]; rfl
    step with prov_lt_spec q.service s (alloc.vec.Vec.deref q.blob) b as ⟨b1, hb1⟩
    rw [← hpq] at hb1
    split
    · rename_i hb1t
      have hlt : compare (provOf q) (s.val, sbytes b) = .lt := by
        rw [hb1] at hb1t; exact of_decide_eq_true hb1t
      step as ⟨i2, hi2⟩
      apply prov_find_loop_spec p s b i2 h (by scalar_tac)
      intro j hj hji
      rcases Nat.lt_or_ge j i.val with hj' | hj'
      · exact hlo j hj hj'
      · have : j = i.val := by scalar_tac
        subst this; rw [← hq]; exact hlt
    · rename_i hb1f
      have hnlt : compare (provOf q) (s.val, sbytes b) ≠ .lt := by
        intro hc; rw [hb1, decide_eq_true hc] at hb1f; simp at hb1f
      step with prov_lt_spec s q.service b (alloc.vec.Vec.deref q.blob) as ⟨b2, hb2⟩
      rw [← hpq] at hb2
      try simp only [WP.spec_ok]
      unfold Found
      by_cases hgt : compare (s.val, sbytes b) (provOf q) = .lt
      · have hb2t : b2 = true := by rw [hb2]; exact decide_eq_true hgt
        simp only [hb2t, decide_not, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by scalar_tac, fun j hj hji => hlo j hj hji, fun j hj hij => ?_⟩
        have hqg : compare (provOf p.val[i.val]) (s.val, sbytes b) = .gt := by
          rw [← hq, Std.OrientedCmp.gt_iff_lt]; exact hgt
        rcases Nat.lt_or_ge i.val j with hij' | hij'
        · have hlt2 : compare (provOf p.val[i.val]) (provOf p.val[j]) = .lt := by
            have := List.pairwise_iff_getElem.mp h i.val j (by simpa using hil) (by simpa using hj) hij'
            simpa using this
          rw [Std.OrientedCmp.gt_iff_lt] at hqg ⊢
          exact lt_trans hqg hlt2
        · have : j = i.val := by omega
          subst this; exact hqg
      · have hb2f : b2 = false := by rw [hb2]; exact decide_eq_false hgt
        simp only [hb2f, decide_not, Bool.not_false, ↓reduceIte]
        refine ⟨hil, ?_⟩
        have heq : compare (provOf q) (s.val, sbytes b) = .eq := by
          cases hc : compare (provOf q) (s.val, sbytes b) with
          | lt => exact absurd hc hnlt
          | eq => rfl
          | gt => exact absurd (Std.OrientedCmp.gt_iff_lt.mp hc) hgt
        rw [← hq]; exact Std.LawfulEqCmp.eq_of_compare heq
  · rename_i hge
    simp only [WP.spec_ok]
    unfold Found
    simp only [Bool.false_eq_true, ↓reduceIte, Slice.len]
    refine ⟨by simp, fun j hj hji => hlo j hj (by scalar_tac), fun j hj hij => by simp at hij; omega⟩
termination_by p.val.length - i.val
decreasing_by scalar_decr_tac

theorem prov_find_spec (p : Slice ctx.Provision) (s : U32) (b : Slice U8) (h : Asc (p.val.map provOf)) :
    host.accumulate.prov_find p s b ⦃ r => Found provOf (s.val, sbytes b) p.val r ⦄ := by
  unfold host.accumulate.prov_find
  exact prov_find_loop_spec p s b 0#usize h (by simp) (fun j _ hj => by simp at hj)

/-- `found` is membership in the bridged set. -/
theorem found_iff_contains (v : alloc.vec.Vec ctx.Provision) (k : Nat × List UInt8) (r : Bool × Usize)
    (h : SetInv provOf v) (hf : Found provOf k v.val r) :
    r.1 = (sortedSet provOf v).contains k := by
  have hmem : (sortedSet provOf v).contains k = (v.val.map provOf).contains k := by
    simp only [sortedSet]
    rw [Std.ExtTreeSet.contains_ofList]
  rw [hmem]
  unfold Found at hf
  split at hf
  · rename_i hr
    obtain ⟨hi, hk⟩ := hf
    rw [hr]; symm
    rw [List.contains_iff_mem, ← hk]
    exact List.mem_map_of_mem (List.getElem_mem hi)
  · rename_i hr
    obtain ⟨hi, hlt, hgt⟩ := hf
    simp only [Bool.not_eq_true] at hr
    rw [hr]; symm
    rw [Bool.eq_false_iff]
    intro hc
    rw [List.contains_iff_mem] at hc
    obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rcases Nat.lt_or_ge j r.2.val with hji | hji
    · have := hlt j hj hji; rw [hyk] at this; simp at this
    · have := hgt j hj hji; rw [hyk] at this; simp at this

/-- Inserting a provision at the position `prov_find` returned (when it is absent): the bridged set
    gains it and stays strictly ascending. -/
theorem prov_insert (v : alloc.vec.Vec ctx.Provision) (x : ctx.Provision) (r : Bool × Usize)
    (h : SetInv provOf v) (hf : Found provOf (provOf x) v.val r) (hr : r.1 = false)
    (v' : alloc.vec.Vec ctx.Provision) (hv' : v'.val = v.val.take r.2.val ++ x :: v.val.drop r.2.val) :
    sortedSet provOf v' = (sortedSet provOf v).insert (provOf x) ∧ SetInv provOf v' := by
  unfold Found at hf
  simp only [hr, Bool.false_eq_true, ↓reduceIte] at hf
  obtain ⟨hi, hlt, hgt⟩ := hf
  have hasc : Asc ((v.val.take r.2.val ++ x :: v.val.drop r.2.val).map provOf) := by
    rw [List.map_append, List.map_cons, List.map_take, List.map_drop]
    apply asc_insert_middle _ r.2.val _ h
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_take, List.length_map] at hj
      simpa using hlt j (by omega) (by omega)
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      simp only [List.length_drop, List.length_map] at hj
      have := hgt (r.2.val + j) (by omega) (by omega)
      rw [Std.OrientedCmp.gt_iff_lt] at this
      simpa using this
  have hmem : ∀ y, y ∈ (v.val.take r.2.val ++ x :: v.val.drop r.2.val).map provOf ↔
      y = provOf x ∨ y ∈ v.val.map provOf := by
    intro y
    rw [← insertIdx_eq_take_drop _ _ _ hi, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (List.mem_insertIdx hi).mp hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr ⟨z, hz, rfl⟩
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨x, (List.mem_insertIdx hi).mpr (Or.inl rfl), rfl⟩
      · exact ⟨z, (List.mem_insertIdx hi).mpr (Or.inr hz), rfl⟩
  exact sortedSet_insert_of_mem provOf v v' x (by unfold SetInv; rw [hv']; exact hasc)
    (by rw [hv']; exact hmem)

/-! ## provide -/

/-- `provide`'s checks and commit on $x$ for a service id $s$ and the blob $\mathbf{i}$.
    `hpv`: the provisions vector can take one more element (physical capacity). -/
theorem provide_checked_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (x : ctx.Implications) (s : U32) (i : alloc.vec.Vec U8) (z : U64) (hx : ImplInv x)
    (hpv : x.provisions.val.length < Usize.max) :
    host.accumulate.provide_checked hs x s i z ⦃ r =>
      r.1.val = (Spec.Acc.provideStep (implicationsOf x) s.val (bytes i) z.val).1 ∧
      implicationsOf r.2 = (Spec.Acc.provideStep (implicationsOf x) s.val (bytes i) z.val).2 ∧
      ImplInv r.2 ⦄ := by
  obtain ⟨hh, hhe, hho⟩ := Refines.JamAccount.hash_sbytes hH (alloc.vec.Vec.deref i)
  rw [Refines.JamAccount.sbytes_deref] at hho
  unfold host.accumulate.provide_checked Spec.Acc.provideStep
  simp only [hhe]
  step with WP.spec_and (sortedMap_get_spec _ u32Nat accountOf u32_keyRefines x.state.accounts s hx.1.1.1)
    (sortedMap_get_mem_u32 x.state.accounts s hx.1.1.1) as ⟨oa, hoa, hmem⟩
  have hget : (implicationsOf x).state.accounts.get? s.val = oa.map accountOf := by
    rw [hoa]; simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]
  rw [hget]
  cases oa with
  | none => step*; simp_all
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have hA : AcctInv a := hea ▸ hx.1.1.2 e he
    simp only [Option.map_some]
    step with Refines.JamAccount.request_get_spec hs hH a hh z hA as ⟨o1, ho1⟩
    have hoct : octets32 hh = (JAM.Blake2b.hash256 ⟨(bytes i).toArray⟩).toList := hho
    rw [hoct] at ho1
    rw [← ho1]
    step with (show (match o1 with
        | none => ok false
        | some t => ok (decide (alloc.vec.Vec.len t = 0#usize))) ⦃ em =>
          em = decide (o1.map (fun t => slotsOf t.val) = some []) ⦄ from by
      cases o1 with
      | none => simp
      | some t =>
        simp only [WP.spec_ok, Option.map_some, Option.some.injEq, decide_eq_decide]
        constructor
        · intro h0
          have : t.val.length = 0 := by
            have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
          simp [slotsOf, List.eq_nil_of_length_eq_zero this]
        · intro h0
          have : t.val = [] := by simpa [slotsOf] using h0
          apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, this]) as ⟨emp, hemp⟩
    split
    · rename_i hemt
      have hE : o1.map (fun t => slotsOf t.val) = some [] := by simpa [hemp] using hemt
      simp only [hE, ne_eq, not_true_eq_false, ↓reduceIte]
      have hdv : (alloc.vec.Vec.deref x.provisions).val = x.provisions.val := by
        simp [alloc.vec.Vec.deref]
      have hasc : Asc ((alloc.vec.Vec.deref x.provisions).val.map provOf) := by rw [hdv]; exact hx.2.1
      step with prov_find_spec (alloc.vec.Vec.deref x.provisions) s (alloc.vec.Vec.deref i) hasc
        as ⟨found, k, hf⟩
      rw [Refines.JamAccount.sbytes_deref, hdv] at hf
      have hfc := found_iff_contains x.provisions (s.val, bytes i) (found, k) hx.2.1 hf
      have hpr : (implicationsOf x).provisions = sortedSet provOf x.provisions := rfl
      rw [hpr, ← hfc]
      split
      · rename_i hft
        simp only [hft, ↓reduceIte]
        step*
      · rename_i hff
        have hff' : found = false := by simpa using hff
        simp only [hff', Bool.false_eq_true, ↓reduceIte]
        have hf' : Found provOf (provOf ({ service := s, blob := i } : ctx.Provision)) x.provisions.val
            (found, k) := hf
        have hkl : k.val ≤ x.provisions.val.length := by
          unfold Found at hf; simp only [hff', Bool.false_eq_true, ↓reduceIte] at hf; exact hf.1
        split
        · rename_i hkeq
          step as ⟨v, hv⟩
          have hk : k.val = x.provisions.val.length := by
            have := congrArg UScalar.val hkeq; simpa [alloc.vec.Vec.len] using this
          obtain ⟨hset, hinv⟩ := prov_insert x.provisions _ (found, k) hx.2.1 hf' hff' v
            (by rw [hv, hk]; simp)
          try simp only [WP.spec_ok]
          refine ⟨by simp [Spec.Acc.OK_eq, host.general.OK], ?_, ⟨hx.1, hinv, hx.2.2⟩⟩
          simp only [implicationsOf, hset]; rfl
        · rename_i hkne
          have hk : k.val < x.provisions.val.length := by
            have : k.val ≠ x.provisions.val.length := fun h => hkne (by
              apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using h)
            omega
          step as ⟨v, hv⟩
          obtain ⟨hset, hinv⟩ := prov_insert x.provisions _ (found, k) hx.2.1 hf' hff' v
            (by rw [hv, insertIdx_eq_take_drop _ _ _ hkl])
          try simp only [WP.spec_ok]
          refine ⟨by simp [Spec.Acc.OK_eq, host.general.OK], ?_, ⟨hx.1, hinv, hx.2.2⟩⟩
          simp only [implicationsOf, hset]; rfl
    · rename_i hemf
      have hE : ¬ o1.map (fun t => slotsOf t.val) = some [] := by simpa [hemp] using hemf
      simp only [hE, ne_eq, not_false_eq_true, ↓reduceIte]
      step*

/-- `provide` (Ω_♈) on the context. `hpv`: the provisions vector can take one more element. -/
theorem host_provide_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (c : ctx.AccCtx)
    (hc : CtxInv c) (hpv : c.x.provisions.val.length < Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_provide hs inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.provide gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_provide
  step as ⟨o, ho⟩
  step as ⟨z, hz⟩
  step with mem_gas_spec 2264#u64 z (by simp) as ⟨i, hi⟩
  step with add_gas_spec 3980#u64 i _ hi as ⟨g, hg⟩
  step with charge_spec gas g _ hg as ⟨cg, hcg⟩
  rw [Spec.Acc.provide_eq, reg9, ← hz]
  rw [charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    simp only [jam_account.REQUEST_LEN_BOUND]
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = JAM.ServiceAccount.requestLenBound := by
      rw [hi1, hi0]; simp [Nat.shiftLeft_eq, JAM.ServiceAccount.requestLenBound, U64.size, U64.numBits]
    split
    · rename_i hge
      have hzb : z.val ≥ JAM.ServiceAccount.requestLenBound := by rw [← hi1v]; scalar_tac
      simp only [hzb, ↓reduceIte]
      step*
      simp only [AgreesAcc, hostStatusOf, JAM.AccHost.r7, true_and]
      refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
    · rename_i hlt
      have hzb : ¬ z.val ≥ JAM.ServiceAccount.requestLenBound := by rw [← hi1v]; scalar_tac
      simp only [hzb, ↓reduceIte]
      rw [reg8, ← ho]
      step with read_mem_spec inst R hok m μ hR o z h64 as ⟨oi, hoi⟩
      rw [Spec.Acc.readMem_eq] at hoi
      rw [Spec.Acc.accReadMem_eq]
      cases oi with
      | none =>
        simp only [Option.map_none] at hoi
        split at hoi
        · simp at hoi
        · rename_i hnr
          simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
      | some iv =>
        simp only [Option.map_some] at hoi
        split at hoi
        · rename_i hrd
          simp only [Option.some.injEq] at hoi
          simp only [hrd, ↓reduceIte]
          step as ⟨w, hw⟩
          step with tgt_spec w c.x.id as ⟨dd, hdd⟩
          rw [reg7, ← hw]
          have hid : (ctxOf c).1.id = c.x.id.val := rfl
          rw [hid, ← hdd, ← hoi]
          step as ⟨i3, hi3⟩
          have hi3v : i3.val = 2 ^ 32 - 1 := by
            rw [hi3, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
          split
          · rename_i hgt
            have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
            have hps : Spec.Acc.provideStep (ctxOf c).1 dd.val (bytes iv) z.val =
                (JAM.Result.WHO, (ctxOf c).1) := by
              unfold Spec.Acc.provideStep
              rw [show (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts from rfl,
                accounts_get_large _ _ hD]
            rw [hps]
            step*
            simp only [AgreesAcc, hostStatusOf, true_and]
            refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
          · rename_i hle
            have hD : dd.val < 2 ^ 32 := by scalar_tac
            step as ⟨d1, hd1⟩
            have hd1v : d1.val = dd.val := by
              rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
            step with provide_checked_spec hs hH c.x d1 iv z hc.1 hpv as ⟨rr, hr1, hr2, hr3⟩
            rw [hd1v] at hr1 hr2
            obtain ⟨r1, x'⟩ := rr
            simp only at hr1 hr2 hr3 ⊢
            step as ⟨regs1, hregs1⟩
            simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
            refine ⟨⟨by rw [hregs1, regsOf_set7, hr1]; rfl, hR, ?_⟩, ⟨hr3, hc.2⟩⟩
            simp only [ctxOf] at hr2 ⊢
            rw [hr2]
        · simp at hoi

/-- `provide` keeps $x_s$ an account and the total balance (it changes only the provisions). -/
theorem host_provide_keeps {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (c : ctx.AccCtx)
    (hc : CtxInv c) (hpv : c.x.provisions.val.length < Usize.max) (hself : SelfInv c.x)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_provide hs inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.provide gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_provide_spec hs hH inst R hok gas regs m μ hR c hc hpv h64)
  rintro r ⟨hA, hC⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.provide_keeps gas.val (regsOf regs) μ (ctxOf c) hself

/-- `host_provide_spec` at the model hash on the page memory: its parameter hypotheses
    (`HashRefines`, `MemOK`) are satisfiable. -/
theorem host_provide_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (c : ctx.AccCtx) (hc : CtxInv c)
    (hpv : c.x.provisions.val.length < Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_provide Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.provide gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_provide_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR c hc hpv h64


/-- `host_provide_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_provide_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (c : ctx.AccCtx) (hc : CtxInv c)
    (hpv : c.x.provisions.val.length < Usize.max) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_provide jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.provide gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_provide_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR c hc hpv h64
end Refines.JamAccumulate
