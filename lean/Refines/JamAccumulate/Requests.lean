import Refines.JamAccumulate.Account
import Spec.JamAccumulate.RestInv
import Refines.JamHash.Blake2b

/-! # `query`, `solicit` and `forget` refine jam-lean's (accumulation PR6)

Each theorem holds for every memory instance meeting `MemOK` and returns `CtxInv`. The proofs use
jam-lean only through `Spec/JamAccumulate/*.lean` and `Spec/JamAccount.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

theorem regsOf_set78 (r : Std.Array U64 13#usize) (a b : U64) :
    regsOf (Std.Array.set (Std.Array.set r 7#usize a) 8#usize b) =
      ((regsOf r).set 7 (UInt64.ofNat a.val)).set 8 (UInt64.ofNat b.val) := by
  apply Vector.ext
  intro i hi
  simp only [regsOf, Vector.getElem_set, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_map, Std.Array.set_val_eq]
  rw [List.getElem_set, List.getElem_set]
  by_cases h8 : i = 8
  · subst h8; simp
  · by_cases h7 : i = 7
    · subst h7; simp
    · simp [Ne.symm h7, Ne.symm h8]

/-- $(\varphi'_7, \varphi'_8)$ of `query` for a history. -/
theorem query_regs_spec (t : Option (alloc.vec.Vec U32)) :
    host.accumulate.query_regs t ⦃ r =>
      r.1.val = (Spec.Acc.queryRegs (t.map (fun v => slotsOf v.val))).1 ∧
      r.2.val = (Spec.Acc.queryRegs (t.map (fun v => slotsOf v.val))).2 ⦄ := by
  unfold host.accumulate.query_regs
  cases t with
  | none => simp [Spec.Acc.queryRegs, NONE_val]
  | some v =>
    have hlv : (alloc.vec.Vec.len v).val = v.val.length := by simp
    have ne : ∀ k : Usize, v.val.length ≠ k.val → ¬ alloc.vec.Vec.len v = k :=
      fun k hk e => hk (by rw [← hlv, e])
    have eq : ∀ k : Usize, v.val.length = k.val → alloc.vec.Vec.len v = k :=
      fun k hk => UScalar.eq_of_val_eq (by rw [hlv, hk])
    simp only [Option.map_some]
    rcases hl : v.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · simp only [eq 0#usize (by simp [hl]), ↓reduceIte]
      simp [Spec.Acc.queryRegs, slotsOf]
    · have ha := a.hBounds
      simp only [UScalarTy.numBits] at ha
      simp only [ne 0#usize (by simp [hl]), eq 1#usize (by simp [hl]), ↓reduceIte]
      have hsh : ∀ x : Nat, x < 2 ^ 32 → x <<< 32 % U64.size = x * 2 ^ 32 := by
        intro x hx; rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits, UScalarTy.numBits] <;> omega
      step*
      have hi1 : i1.val = a.val := by rw [i1_post, UScalar.cast_val_eq, i_post]; simp [hl, UScalarTy.numBits]; omega
      rw [hi1, hsh _ ha] at i2_post
      simp only [Spec.Acc.queryRegs, slotsOf, List.map, Option.map_some]
      refine ⟨by omega, by simp⟩
    · have ha := a.hBounds
      have hb := b.hBounds
      simp only [UScalarTy.numBits] at ha hb
      simp only [ne 0#usize (by simp [hl]), ne 1#usize (by simp [hl]), eq 2#usize (by simp [hl]), ↓reduceIte]
      have hsh : ∀ x : Nat, x < 2 ^ 32 → x <<< 32 % U64.size = x * 2 ^ 32 := by
        intro x hx; rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits, UScalarTy.numBits] <;> omega
      step*
      have hi1 : i1.val = a.val := by rw [i1_post, UScalar.cast_val_eq, i_post]; simp [hl, UScalarTy.numBits]; omega
      have hi5 : i5.val = b.val := by rw [i5_post, UScalar.cast_val_eq, i4_post]; simp [hl, UScalarTy.numBits]; omega
      rw [hi1, hsh _ ha] at i2_post
      simp only [Spec.Acc.queryRegs, slotsOf, List.map, Option.map_some]
      omega
    · have ha := a.hBounds
      have hb := b.hBounds
      have hc := c.hBounds
      simp only [UScalarTy.numBits] at ha hb hc
      simp only [ne 0#usize (by simp [hl]), ne 1#usize (by simp [hl]), ne 2#usize (by simp [hl]),
        eq 3#usize (by simp [hl]), ↓reduceIte]
      have hsh : ∀ x : Nat, x < 2 ^ 32 → x <<< 32 % U64.size = x * 2 ^ 32 := by
        intro x hx; rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits, UScalarTy.numBits] <;> omega
      step*
      · simp [hl]
      all_goals
        have hi1 : i1.val = a.val := by rw [i1_post, UScalar.cast_val_eq, i_post]; simp [hl, UScalarTy.numBits]; omega
        have hi5 : i5.val = b.val := by rw [i5_post, UScalar.cast_val_eq, i4_post]; simp [hl, UScalarTy.numBits]; omega
        have hi7 : i7.val = c.val := by rw [i7_post, UScalar.cast_val_eq, i6_post]; simp [hl, UScalarTy.numBits]; omega
        rw [hi7, hsh _ hc] at i8_post
      · simp only [U64.max, U64.numBits, UScalarTy.numBits]; omega
      · rw [hi1, hsh _ ha] at i2_post
        simp only [Spec.Acc.queryRegs, slotsOf, List.map]
        omega
    · simp only [ne 0#usize (by simp [hl]), ne 1#usize (by simp [hl]), ne 2#usize (by simp [hl]),
        ne 3#usize (by simp [hl]), ↓reduceIte]
      simp [Spec.Acc.queryRegs, slotsOf, NONE_val]

theorem REQUEST_LEN_BOUND_spec :
    jam_account.REQUEST_LEN_BOUND ⦃ r => r.val = JAM.ServiceAccount.requestLenBound ⦄ := by
  unfold jam_account.REQUEST_LEN_BOUND
  rw [Spec.Acc.requestLenBound_eq]
  step*

theorem regsOf_set78_same (r : Std.Array U64 13#usize) (a : U64) :
    regsOf (Std.Array.set (Std.Array.set r 7#usize a) 8#usize (r.val[8]'(by simp))) =
      JAM.setR7 (regsOf r) a.val := by
  apply Vector.ext
  intro i hi
  simp only [regsOf, JAM.setR7, Vector.getElem_set, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_map, Std.Array.set_val_eq]
  rw [List.getElem_set, List.getElem_set]
  by_cases h8 : i = 8
  · subst h8; simp
  · by_cases h7 : i = 7
    · subst h7; simp
    · simp [Ne.symm h7, Ne.symm h8]

/-- `query`'s registers for service $d$ (WHO with $\varphi_8$ kept if absent). -/
theorem query_lookup_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (x : ctx.Implications) (d : U32) (h : Std.Array U8 32#usize) (z r8 : U64) (hx : ImplInv x) :
    host.accumulate.query_lookup hs x.state.accounts d h z r8 ⦃ r =>
      match (implicationsOf x).state.accounts.get? d.val with
      | none => r.1.val = JAM.Result.WHO ∧ r.2 = r8
      | some A => r.1.val = (Spec.Acc.queryRegs (A.requestGet (octets32 h) z.val)).1 ∧
          r.2.val = (Spec.Acc.queryRegs (A.requestGet (octets32 h) z.val)).2 ⦄ := by
  unfold host.accumulate.query_lookup
  step with WP.spec_and (sortedMap_get_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1)
    (sortedMap_get_mem_u32 x.state.accounts d hx.1.1.1) as ⟨oa, hoa, hmem⟩
  have hget : (implicationsOf x).state.accounts.get? d.val = oa.map accountOf := by
    rw [hoa]; simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]
  rw [hget]
  cases oa with
  | none => step*; simpa using «JAM.Result.WHO_post»
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have hA : AcctInv a := hea ▸ hx.1.1.2 e he
    simp only [Option.map_some]
    step with Refines.JamAccount.request_get_spec hs hH a h z hA as ⟨t, ht⟩
    step with query_regs_spec t as ⟨r, h1, h2⟩
    rw [ht] at h1 h2
    exact ⟨h1, h2⟩

/-- The 32 octets read at `o` as an array: jam-lean's `readN`. -/
theorem hash32_of_read (μ : PVM.Memory) (o : U64) (hv : alloc.vec.Vec U8)
    (hoh : bytes hv = μ.readN o.val 32) :
    host.accumulate.hash32 (alloc.vec.Vec.deref hv) ⦃ hh => octets32 hh = μ.readN o.val 32 ⦄ := by
  have hl := congrArg List.length hoh
  simp only [bytes, List.length_map, Spec.Pvm.length_readN] at hl
  have hl32 : 32 ≤ (alloc.vec.Vec.deref hv).val.length := by simp [alloc.vec.Vec.deref]; omega
  step with hash32_spec (alloc.vec.Vec.deref hv) hl32 as ⟨hh, hhh⟩
  rw [← hoh]
  unfold octets32
  rw [hhh]
  simp only [bytes, alloc.vec.Vec.deref, List.map_take]
  simp only [Slice.from_val]
  exact List.take_of_length_le (by simp only [List.length_map]; omega)

theorem contains_of_selfInv (c : ctx.AccCtx) (hself : SelfInv c.x) :
    (ctxOf c).1.state.accounts.contains (ctxOf c).1.id = true := by
  unfold SelfInv at hself
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.isSome_getElem?_eq_contains] at hself
  exact hself

/-- $\Omega_Q$, `query`. -/
theorem host_query_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (c : ctx.AccCtx)
    (hc : CtxInv c) (hself : SelfInv c.x) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_query hs inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.query gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_query
  step as ⟨o, ho⟩
  step as ⟨z, hz⟩
  step with charge_spec gas (some 643#u64) 643 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.query_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step with REQUEST_LEN_BOUND_spec as ⟨lb, hlb⟩
    rw [reg9, ← hz, ← hlb]
    split
    · rename_i hge
      have : z.val ≥ lb.val := by scalar_tac
      simp only [ge_iff_le, this, ↓reduceIte]
      step*
      simp only [AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq]
      refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
    · rename_i hlt
      have : ¬ z.val ≥ lb.val := by scalar_tac
      simp only [ge_iff_le, this, ↓reduceIte]
      rw [reg8, ← ho]
      step with read_mem_spec inst R hok m μ hR o 32#u64 h64 as ⟨oh, hoh⟩
      rw [Spec.Acc.readMem_eq] at hoh
      rw [Spec.Acc.accReadMem_eq]
      cases oh with
      | none =>
        simp only [Option.map_none] at hoh
        split at hoh
        · simp at hoh
        · rename_i hnr
          simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
      | some hv =>
        simp only [Option.map_some] at hoh
        split at hoh
        · rename_i hrd
          simp only [Option.some.injEq] at hoh
          simp only [hrd, ↓reduceIte]
          step with hash32_of_read μ o hv hoh as ⟨hh, hoct⟩
          step as ⟨w, hw⟩
          step with tgt_spec w c.x.id as ⟨dd, hdd⟩
          rw [Spec.Acc.namedAccount_self _ _ (contains_of_selfInv c hself), reg7, ← hw, ← hoct]
          have hid : (ctxOf c).1.id = c.x.id.val := rfl
          rw [hid, ← hdd]
          step as ⟨i1, hi1⟩
          have hi1v : i1.val = 2 ^ 32 - 1 := by
            rw [hi1, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
          split
          · rename_i hgt
            have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
            rw [show (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts from rfl,
              accounts_get_large _ _ hD]
            step*
            simp only [AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq]
            refine ⟨⟨?_, hR, trivial⟩, hc⟩
            rw [regs2_post, regs1_post, ho, regsOf_set78_same, «JAM.Result.WHO_post»]
          · rename_i hle
            have hD : dd.val < 2 ^ 32 := by scalar_tac
            step as ⟨d1, hd1⟩
            have hd1v : d1.val = dd.val := by
              rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
            step with query_lookup_spec hs hH c.x d1 hh z o hc.1 as ⟨r7, r8, hp⟩
            rw [hd1v] at hp
            step*
            have hacc : (ctxOf c).1.state.accounts = (implicationsOf c.x).state.accounts := rfl
            rw [hacc]
            revert hp
            cases (implicationsOf c.x).state.accounts.get? dd.val with
            | none =>
              rintro ⟨h7, h8⟩
              simp only [AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq]
              refine ⟨⟨?_, hR, trivial⟩, hc⟩
              rw [regs2_post, regs1_post, h8, ho, regsOf_set78_same, h7]
            | some A =>
              rintro ⟨h7, h8⟩
              simp only [AgreesAcc, hostStatusOf, true_and]
              refine ⟨⟨?_, hR, trivial⟩, hc⟩
              rw [regs2_post, regs1_post, regsOf_set78, h7, h8]
        · simp at hoh

theorem pair_spec (a b : U32) : host.accumulate.pair a b ⦃ v => v.val = [a, b] ⦄ := by
  unfold host.accumulate.pair
  step*

theorem triple_spec (a b c : U32) : host.accumulate.triple a b c ⦃ v => v.val = [a, b, c] ⦄ := by
  unfold host.accumulate.triple
  step with pair_spec a b as ⟨v, hv⟩
  step*
  have := Bridge.Pvm.usize_max_lt; simp [hv]; scalar_tac

/-- The history `solicit` sets. -/
theorem solicit_history_spec (t : Option (alloc.vec.Vec U32)) (slot : U32) :
    host.accumulate.solicit_history t slot ⦃ r =>
      r.map (fun v => slotsOf v.val) = Spec.Acc.solicitHistory (t.map (fun v => slotsOf v.val)) slot.val ∧
      ∀ v, r = some v → v.val.length ≤ 3 ⦄ := by
  unfold host.accumulate.solicit_history
  cases t with
  | none => simp [Spec.Acc.solicitHistory, alloc.vec.Vec.new, slotsOf]
  | some v =>
    have hlv : (alloc.vec.Vec.len v).val = v.val.length := by simp
    simp only [Option.map_some]
    by_cases h2 : v.val.length = 2
    · have : alloc.vec.Vec.len v = 2#usize := UScalar.eq_of_val_eq (by rw [hlv, h2]; rfl)
      simp only [this, ↓reduceIte]
      rcases hl : v.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [hl] at h2
      step*
      step with triple_spec i1 i2 slot as ⟨w, hw⟩
      simp_all [Spec.Acc.solicitHistory, slotsOf]
    · have : ¬ alloc.vec.Vec.len v = 2#usize := fun e => h2 (by rw [← hlv, e]; rfl)
      simp only [this, ↓reduceIte, WP.spec_ok]
      rcases hl : v.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [Spec.Acc.solicitHistory, slotsOf]

/-- `solicit`'s checks and commit on $x$. -/
theorem solicit_checked_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (x : ctx.Implications) (d : U32) (h : Std.Array U8 32#usize) (z slot : U32) (hx : ImplInv x)
    (hcap : XCap x) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.solicit_checked hs x d h z slot ⦃ r =>
      r.1.val = (Spec.Acc.solicitStep (implicationsOf x) d.val (octets32 h) z.val slot.val).1 ∧
      implicationsOf r.2 = (Spec.Acc.solicitStep (implicationsOf x) d.val (octets32 h) z.val slot.val).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.solicit_checked Spec.Acc.solicitStep
  step with WP.spec_and (sortedMap_get_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1)
    (sortedMap_get_mem_u32 x.state.accounts d hx.1.1.1) as ⟨oa, hoa, hmem⟩
  have hget : (implicationsOf x).state.accounts.get? d.val = oa.map accountOf := by
    rw [hoa]; simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]
  rw [hget]
  cases oa with
  | none => step*; simp_all
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have hA : AcctInv a := hea ▸ hx.1.1.2 e he
    simp only [Option.map_some]
    step as ⟨zi, hzi⟩
    have hziv : zi.val = z.val := by rw [hzi, UScalar.cast_val_eq]; have := z.hBounds; simp [UScalarTy.numBits] at *; omega
    step with Refines.JamAccount.request_get_spec hs hH a h zi hA as ⟨o1, ho1⟩
    rw [hziv] at ho1
    step with solicit_history_spec o1 slot as ⟨t, ht, htl⟩
    rw [ho1] at ht
    step with Refines.JamAccount.request_set_counts_spec hs hH a h z hA as ⟨key, counts, hkey, hc⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨funds, hfunds⟩
    have hfv : funds.val = (accountOf a).balance + (accountOf a).supervisorBalance := by
      rw [hfunds, hi, hi1]; simp [UScalar.cast_val_eq, accountOf, UScalarTy.numBits]
      have := a.balance.hBounds; have := a.supervisor_balance.hBounds
      rw [Nat.mod_eq_of_lt (by simp_all [UScalarTy.numBits]; omega),
        Nat.mod_eq_of_lt (by simp_all [UScalarTy.numBits]; omega)]
    cases t with
    | none =>
      simp only [Option.map_none] at ht
      rw [← ht]
      step*
    | some t1 =>
      simp only [Option.map_some] at ht
      rw [← ht]
      dsimp only
      have hsf := Spec.Acc.requestSet_fields (accountOf a) (octets32 h) z.val (slotsOf t1.val)
      step with may_modify_spec x d hx as ⟨b, hb⟩
      rw [← hb]
      split
      · rename_i hbt
        simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases counts with
        | none =>
          have hof : JAM.AccHost.overFull ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)) = true := by
            rw [Spec.Acc.overFull_eq, hsf.2.2.2.1, hsf.2.2.2.2]; simp only [Bool.or_eq_true, decide_eq_true_eq]
            have hai : (accountOf a).items = a.items.val := rfl
            have hao : (accountOf a).octets = a.octets.val := rfl
            rw [hai, hao]
            simp only at hc
            by_cases hx' : ((accountOf a).requestGet (octets32 h) z.val).isSome <;>
              simp only [hx', ↓reduceIte, Bool.false_eq_true] at hc ⊢ <;> omega
          simp only [hof, ↓reduceIte]
          step*
        | some cc =>
          obtain ⟨items, octets⟩ := cc
          obtain ⟨hiv, hov⟩ := hc
          dsimp only
          step with Refines.JamAccount.threshold_spec items octets a.gratis as ⟨th, hth⟩
          have hI' : items.val = (if ((accountOf a).requestGet (octets32 h) z.val).isSome then (accountOf a).items
              else (accountOf a).items + 2) := by rw [hiv]; split <;> rfl
          have hO' : octets.val = (if ((accountOf a).requestGet (octets32 h) z.val).isSome then (accountOf a).octets
              else (accountOf a).octets + (81 + z.val)) := by rw [hov]; split <;> rfl
          have hI : ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)).items = items.val := by
            rw [hsf.2.2.2.1, hI']
          have hO : ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)).octets = octets.val := by
            rw [hsf.2.2.2.2, hO']
          have hmin : ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)).minBalance = th.val := by
            rw [Spec.Account.minBalance_eq, hth, hsf.2.2.1, hI, hO]; rfl
          have hof : JAM.AccHost.overFull ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)) =
              decide (th.val > funds.val) := by
            have hit : ¬ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)).items ≥ 2 ^ 32 := by
              rw [hI]; have := items.hBounds; simp [UScalarTy.numBits] at this; omega
            have hot : ¬ ((accountOf a).requestSet (octets32 h) z.val (slotsOf t1.val)).octets ≥ 2 ^ 64 := by
              rw [hO]; have := octets.hBounds; simp [UScalarTy.numBits] at this; omega
            rw [Spec.Acc.overFull_eq, hmin, hsf.1, hsf.2.1, ← hfv]
            simp only [hit, hot, decide_false, Bool.or_false]
          split
          · rename_i hgt
            have : th.val > funds.val := hgt
            simp only [hof, this, decide_true, ↓reduceIte]
            step*
          · rename_i hle
            have : ¬ th.val > funds.val := hle
            simp only [hof, this, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with sortedMap_get_mut_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1
              as ⟨o2, back, hg1, hg2, hg3, hg4⟩
            cases o2 with
            | none =>
              simp only [Option.map_none] at hg1
              rw [← hoa] at hg1; simp at hg1
            | some a1 =>
              obtain ⟨e1, he1, hea1⟩ := hg2 a1 rfl
              have hA1 : AcctInv a1 := hea1 ▸ hx.1.1.2 e1 he1
              have heq : a1 = a := by
                apply accountOf_injective a1 a hA1 hA
                have := hg1.trans hoa.symm
                simpa using this
              subst heq
              have hcapa : a1.entries.val.length < Usize.max := hea ▸ hcap.1 e he
              have ht3 : 9 + 4 * (alloc.vec.Vec.deref t1).val.length ≤ Usize.max := by
                have := htl t1 rfl
                rw [usize_max_of_h64 h64]; simp [alloc.vec.Vec.deref]; omega
              step with Refines.JamAccount.request_commit_spec a1 key (alloc.vec.Vec.deref t1) items octets hA
                hcapa ht3 as ⟨a2, ha2, hA2⟩
              step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified d hx.2.2 hcap.2 as ⟨ss, hss, hssi⟩
              have hrs2 : accountOf a2 = (accountOf a1).requestSet (octets32 h) z.val (slotsOf t1.val) := by
                rw [ha2, hI', hO', Spec.Account.requestSet_eq, ← hkey]
                simp only [alloc.vec.Vec.deref, Slice.from_val]
              obtain ⟨hmap, hminv, hmem2⟩ := hg3 a2 rfl
              refine ⟨by simp [Spec.Acc.OK_eq, host.general.OK], ?_, ?_⟩
              · rw [Spec.Acc.putAcct_eq]
                simp only [implicationsOf, partialStateOf, accountsOf, hss, hmap, hrs2]
                rfl
              · refine ⟨⟨⟨hminv, ?_⟩, hx.1.2⟩, hx.2.1, hssi⟩
                intro e' he'
                rcases hmem2 e' he' with hm | hv
                · exact hx.1.1.2 e' hm
                · rw [hv]; exact hA2
      · rename_i hbf
        have : b = false := by simpa using hbf
        simp only [this, Bool.not_false, ↓reduceIte]
        step*

/-- $\Omega_S$, `solicit`. -/
theorem host_solicit_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (env : JAM.AccEnv) (henv : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c) (hcap : XCap c.x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_solicit hs inst gas regs m slot c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.solicit env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_solicit
  step as ⟨o, ho⟩
  step as ⟨z, hz⟩
  step with charge_spec gas (some 2193#u64) 2193 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.solicit_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step with REQUEST_LEN_BOUND_spec as ⟨lb, hlb⟩
    rw [reg9, ← hz, ← hlb]
    split
    · rename_i hge
      have : z.val ≥ lb.val := by scalar_tac
      simp only [ge_iff_le, this, ↓reduceIte]
      step*
      simp only [AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq]
      refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
    · rename_i hlt
      have hzl : ¬ z.val ≥ lb.val := by scalar_tac
      simp only [ge_iff_le, hzl, ↓reduceIte]
      rw [reg8, ← ho]
      step with read_mem_spec inst R hok m μ hR o 32#u64 h64 as ⟨oh, hoh⟩
      rw [Spec.Acc.readMem_eq] at hoh
      rw [Spec.Acc.accReadMem_eq]
      cases oh with
      | none =>
        simp only [Option.map_none] at hoh
        split at hoh
        · simp at hoh
        · rename_i hnr
          simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
      | some hv =>
        simp only [Option.map_some] at hoh
        split at hoh
        · rename_i hrd
          simp only [Option.some.injEq] at hoh
          simp only [hrd, ↓reduceIte]
          step with hash32_of_read μ o hv hoh as ⟨hh, hoct⟩
          step as ⟨w, hw⟩
          step with tgt_spec w c.x.id as ⟨dd, hdd⟩
          rw [reg7, ← hw, ← hoct, henv]
          have hid : (ctxOf c).1.id = c.x.id.val := rfl
          rw [hid, ← hdd]
          step as ⟨i1, hi1⟩
          have hi1v : i1.val = 2 ^ 32 - 1 := by
            rw [hi1, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
          split
          · rename_i hgt
            have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
            have hss : Spec.Acc.solicitStep (ctxOf c).1 dd.val (octets32 hh) z.val slot.val =
                (JAM.Result.WHO, (ctxOf c).1) := by
              unfold Spec.Acc.solicitStep
              rw [show (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts from rfl,
                accounts_get_large _ _ hD]
            rw [hss]
            step*
            simp only [AgreesAcc, hostStatusOf, true_and]
            refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
          · rename_i hle
            have hD : dd.val < 2 ^ 32 := by scalar_tac
            step as ⟨d1, hd1⟩
            have hd1v : d1.val = dd.val := by
              rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
            step as ⟨z1, hz1⟩
            have hz1v : z1.val = z.val := by
              rw [hz1, UScalar.cast_val_eq]
              rw [hlb, Spec.Acc.requestLenBound_eq] at hzl
              exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
            step with solicit_checked_spec hs hH c.x d1 hh z1 slot hc.1 hcap h64 as ⟨rr, hr1, hr2, hr3⟩
            rw [hd1v, hz1v] at hr1 hr2
            obtain ⟨r1, x'⟩ := rr
            simp only at hr1 hr2 hr3 ⊢
            step as ⟨regs1, hregs1⟩
            simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
            refine ⟨⟨by rw [hregs1, regsOf_set7, hr1]; rfl, hR, ?_⟩, ⟨hr3, hc.2⟩⟩
            simp only [ctxOf] at hr2 ⊢
            rw [hr2]
        · simp at hoh

/-! ## Updating an existing request needs no capacity -/

/-- `insert` at a key the storage dictionary already holds: no growth, so no capacity bound. -/
theorem entries_insert_present_spec (m : jam_collections.SortedMap jam_account.Key27 (alloc.vec.Vec U8))
    (k : jam_account.Key27) (v : alloc.vec.Vec U8) (h : MapInv Bridge.Account.key27 m)
    (hp : ((sortedMap Bridge.Account.key27 bytes m)[Bridge.Account.key27 k]?).isSome) :
    jam_collections.SortedMap.insert jam_account.Key27.Insts.Jam_collectionsKey m k v ⦃ m' =>
      sortedMap Bridge.Account.key27 bytes m' =
        (sortedMap Bridge.Account.key27 bytes m).insert (Bridge.Account.key27 k) (bytes v) ∧
      MapInv Bridge.Account.key27 m' ⦄ := by
  unfold jam_collections.SortedMap.insert
  step with sortedMap_find_spec _ Bridge.Account.key27 Refines.JamAccount.key27_keyRefines m k h
    as ⟨found, i, hf⟩
  unfold Found at hf
  have hL : Spec.Collections.Asc ((m.val.map (entry Bridge.Account.key27 bytes)).map Prod.fst) := by
    rw [map_entry_fst]; exact h
  split
  · have hfd : found = true := by assumption
    simp only [hfd, ↓reduceIte] at hf
    obtain ⟨hi, hk⟩ := hf
    step*
    have hset : (index_mut_back { key := e.key, value := v }).val =
        m.val.set i.val {m.val[i.val] with value := v} := by
      rw [index_mut_back_post, e_post]; simp [alloc.vec.Vec.set]
    have hkeys : (index_mut_back { key := e.key, value := v }).val.map (fun x => Bridge.Account.key27 x.key) =
        m.val.map (fun x => Bridge.Account.key27 x.key) := by
      rw [hset, List.map_set]
      have : Bridge.Account.key27 m.val[i.val].key =
          (m.val.map (fun x => Bridge.Account.key27 x.key))[i.val]'(by simpa using hi) := by
        simp
      simp only [this, List.set_getElem_self]
    refine sortedMap_insert_of_entries Bridge.Account.key27 bytes m _ k v h
      (by unfold MapInv; rw [hkeys]; exact h) ?_
    intro k' w
    rw [hset]
    exact entries_replace Bridge.Account.key27 bytes m.val k v i.val hi hk h k' w
  · have hfd : found = false := by simpa using ‹¬found = true›
    simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hf
    obtain ⟨_, hlt, hgt⟩ := hf
    rw [sortedMap_getElem?_of_not_found Bridge.Account.key27 bytes m k i.val hlt hgt] at hp
    simp at hp

/-- `request_set` on a request that exists: jam-lean's `requestSet`, with no capacity bound (the
    dictionary does not grow and the footprint is unchanged). -/
theorem request_set_present_spec {T : Type} (inst : jam_hash.Blake2b256 T) (hH : HashRefines inst.hash256)
    (a : jam_account.ServiceAccount) (h : Std.Array U8 32#usize) (z : U32) (t : Slice U32) (ha : AcctInv a)
    (hex : ((accountOf a).requestGet (octets32 h) z.val).isSome) (ht : 9 + 4 * t.val.length ≤ Usize.max) :
    jam_account.ServiceAccount.request_set inst a h z t ⦃ r =>
      accountOf r.2 = (accountOf a).requestSet (octets32 h) z.val (slotsOf t.val) ∧ AcctInv r.2 ⦄ := by
  unfold jam_account.ServiceAccount.request_set
  step with Refines.JamAccount.request_set_counts_spec inst hH a h z ha as ⟨key, c, hkey, hc⟩
  simp only [hex, ↓reduceIte] at hc
  cases c with
  | none =>
    simp only at hc
    have := a.items.hBounds; have := a.octets.hBounds
    simp [UScalarTy.numBits] at *; omega
  | some p =>
    obtain ⟨i, o⟩ := p
    obtain ⟨hi, ho⟩ := hc
    simp only at hi ho ⊢
    unfold jam_account.ServiceAccount.request_commit
    step with Refines.JamAccount.encode_slots_spec t ht as ⟨v, hv⟩
    have hp : ((sortedMap Bridge.Account.key27 bytes a.entries)[Bridge.Account.key27 key]?).isSome := by
      rw [Spec.Account.requestGet_eq] at hex
      split at hex
      · rw [hkey, ← Refines.JamAccount.accountOf_entries, ← Std.ExtTreeMap.get?_eq_getElem?]
        cases hg : (accountOf a).entries.get? (JAM.ServiceAccount.requestKey (octets32 h) z.val) with
        | none => rw [hg] at hex; simp at hex
        | some _ => simp
      · simp at hex
    step with entries_insert_present_spec a.entries key v ha.1 hp as ⟨sm, hsm, hinv⟩
    refine ⟨?_, hinv, ha.2⟩
    rw [Spec.Account.requestSet_eq]
    simp only [hex, ↓reduceIte]
    simp only [accountOf, hsm, hv, hkey, hi, ho]

/-- $y < t - \mathsf{D}$ in $\mathbb{Z}$. -/
theorem expired_spec (y slot d : U32) :
    host.accumulate.expired y slot d ⦃ b => b = decide ((y.val : Int) < (slot.val : Int) - d.val) ⦄ := by
  unfold host.accumulate.expired
  have hy := y.hBounds; have hs := slot.hBounds; have hd := d.hBounds
  simp only [UScalarTy.numBits] at hy hs hd
  have hm : ∀ x : U32, x.val ≤ IScalar.max .I64 := by
    intro x; have := x.hBounds; simp only [UScalarTy.numBits] at this; scalar_tac
  step with UScalar.hcast_inBounds_spec .I64 y (hm y) as ⟨i, hi⟩
  step with UScalar.hcast_inBounds_spec .I64 slot (hm slot) as ⟨i1, hi1⟩
  step with UScalar.hcast_inBounds_spec .I64 d (hm d) as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [decide_eq_decide]
  have e : (i < i3) ↔ i.val < i3.val := Iff.rfl
  rw [e, hi, hi3, hi1, hi2]

/-- What `forget` does to a history: 0 erase, 1 erase and drop the preimage, 2 set the history, 3 HUH. -/
theorem forget_action_spec (t : Option (alloc.vec.Vec U32)) (slot d : U32) :
    host.accumulate.forget_action t slot d ⦃ r =>
      (match t.map (fun v => slotsOf v.val) with
        | some [] => r.1.val = 0
        | some [_, y] => if decide ((y : Int) < (slot.val : Int) - d.val) then r.1.val = 1 else r.1.val = 3
        | some [p] => r.1.val = 2 ∧ slotsOf r.2.val = [p, slot.val]
        | some [_, y, w] => if decide ((y : Int) < (slot.val : Int) - d.val) then
            r.1.val = 2 ∧ slotsOf r.2.val = [w, slot.val] else r.1.val = 3
        | _ => r.1.val = 3) ∧ r.2.val.length ≤ 3 ⦄ := by
  unfold host.accumulate.forget_action
  cases t with
  | none => simp [alloc.vec.Vec.new]
  | some v =>
    have hlv : (alloc.vec.Vec.len v).val = v.val.length := by simp
    have ne : ∀ k : Usize, v.val.length ≠ k.val → ¬ alloc.vec.Vec.len v = k :=
      fun k hk e => hk (by rw [← hlv, e])
    have eq : ∀ k : Usize, v.val.length = k.val → alloc.vec.Vec.len v = k :=
      fun k hk => UScalar.eq_of_val_eq (by rw [hlv, hk])
    simp only [Option.map_some]
    rcases hl : v.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩
    · simp only [eq 0#usize (by simp [hl]), ↓reduceIte]
      simp [slotsOf, alloc.vec.Vec.new]
    · simp only [ne 0#usize (by simp [hl]), eq 1#usize (by simp [hl]), ↓reduceIte]
      step*
      step with pair_spec i slot as ⟨w, hw⟩
      simp_all [slotsOf]
    · simp only [ne 0#usize (by simp [hl]), ne 1#usize (by simp [hl]), eq 2#usize (by simp [hl]), ↓reduceIte]
      step*
      step with expired_spec i slot d as ⟨bb, hbb⟩
      simp only [hl, List.getElem_cons_succ, List.getElem_cons_zero] at i_post
      subst i_post
      simp only [slotsOf, List.map]
      split <;> simp_all [alloc.vec.Vec.new]
    · simp only [ne 0#usize (by simp [hl]), ne 1#usize (by simp [hl]), ne 2#usize (by simp [hl]),
        eq 3#usize (by simp [hl]), ↓reduceIte]
      step*
      step with expired_spec i slot d as ⟨bb, hbb⟩
      simp only [hl, List.getElem_cons_succ, List.getElem_cons_zero] at i_post
      subst i_post
      simp only [slotsOf, List.map]
      split
      · rename_i hbt
        step*
        · simp [hl]
        · step with pair_spec i slot as ⟨w, hw⟩
          simp only [hl, List.getElem_cons_succ, List.getElem_cons_zero] at i_post
          subst i_post
          simp_all
      · simp_all [alloc.vec.Vec.new]
    · simp only [ne 0#usize (by simp [hl]), ne 1#usize (by simp [hl]), ne 2#usize (by simp [hl]),
        ne 3#usize (by simp [hl]), ↓reduceIte]
      simp [slotsOf, alloc.vec.Vec.new]

/-- `forget_action`'s code against `Spec.Acc.forgetAccount`. -/
theorem forget_act_cases (A : JAM.ServiceAccount) (h : List UInt8) (z slot d : U32) (act : U8)
    (t : alloc.vec.Vec U32)
    (hact : match A.requestGet h z.val with
        | some [] => act.val = 0
        | some [_, y] => if decide ((y : Int) < (slot.val : Int) - d.val) then act.val = 1 else act.val = 3
        | some [p] => act.val = 2 ∧ slotsOf t.val = [p, slot.val]
        | some [_, y, w] => if decide ((y : Int) < (slot.val : Int) - d.val) then
            act.val = 2 ∧ slotsOf t.val = [w, slot.val] else act.val = 3
        | _ => act.val = 3) :
    (act.val = 3 ∧ Spec.Acc.forgetAccount A h z.val slot.val d.val = none) ∨
    (act.val = 0 ∧ Spec.Acc.forgetAccount A h z.val slot.val d.val = some (A.requestErase h z.val)) ∨
    (act.val = 1 ∧ Spec.Acc.forgetAccount A h z.val slot.val d.val =
      some { A.requestErase h z.val with preimages := A.preimages.erase h }) ∨
    (act.val = 2 ∧ (A.requestGet h z.val).isSome ∧
      Spec.Acc.forgetAccount A h z.val slot.val d.val = some (A.requestSet h z.val (slotsOf t.val))) := by
  unfold Spec.Acc.forgetAccount
  rcases hq : A.requestGet h z.val with _ | ⟨⟩ | ⟨p, ⟨⟩ | ⟨y, ⟨⟩ | ⟨w, ⟨⟩ | ⟨v, l⟩⟩⟩⟩ <;>
    rw [hq] at hact <;> simp only at hact ⊢
  · exact Or.inl ⟨hact, trivial⟩
  · exact Or.inr (Or.inl ⟨hact, trivial⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hact.1, by simp, by rw [hact.2]⟩))
  · by_cases ho : (y : Int) < (slot.val : Int) - d.val
    · simp only [ho, decide_true, ↓reduceIte] at hact ⊢
      exact Or.inr (Or.inr (Or.inl ⟨hact, trivial⟩))
    · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte] at hact ⊢
      exact Or.inl ⟨hact, trivial⟩
  · by_cases ho : (y : Int) < (slot.val : Int) - d.val
    · simp only [ho, decide_true, ↓reduceIte] at hact ⊢
      exact Or.inr (Or.inr (Or.inr ⟨hact.1, by simp, by rw [hact.2]⟩))
    · simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte] at hact ⊢
      exact Or.inl ⟨hact, trivial⟩
  · exact Or.inl ⟨hact, trivial⟩

/-- `forget`'s update of the account, once the action is known not to be HUH. -/
theorem forget_update_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (a : jam_account.ServiceAccount) (h : Std.Array U8 32#usize) (z slot d : U32) (act : U8)
    (t : alloc.vec.Vec U32) (ha : AcctInv a) (htl : t.val.length ≤ 3) (h64 : 2 ^ 32 < Usize.max)
    (hcase :
      (act.val = 0 ∧ Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val d.val =
        some ((accountOf a).requestErase (octets32 h) z.val)) ∨
      (act.val = 1 ∧ Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val d.val =
        some { (accountOf a).requestErase (octets32 h) z.val with preimages := (accountOf a).preimages.erase (octets32 h) }) ∨
      (act.val = 2 ∧ ((accountOf a).requestGet (octets32 h) z.val).isSome ∧
        Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val d.val =
          some ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val)))) :
    (if act = 2#u8 then do
        let (_, a3) ← jam_account.ServiceAccount.request_set hs a h z (alloc.vec.Vec.deref t)
        ok a3
      else do
        let a3 ← jam_account.ServiceAccount.request_erase hs a h z
        if act = 1#u8 then do
          let (_, sm) ← jam_collections.SortedMap.remove jam_collections.ArrayU832.Insts.Jam_collectionsKey
            (core.clone.CloneallocvecVec core.clone.CloneU8) a3.preimages h
          ok { a3 with preimages := sm }
        else ok a3) ⦃ a2 =>
      Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val d.val = some (accountOf a2) ∧
      AcctInv a2 ⦄ := by
  rcases hcase with ⟨h0, hF⟩ | ⟨h1, hF⟩ | ⟨h2, hex, hF⟩
  · have n2 : ¬ act = 2#u8 := fun e => by rw [e] at h0; simp at h0
    have n1 : ¬ act = 1#u8 := fun e => by rw [e] at h0; simp at h0
    simp only [n2, n1, ↓reduceIte]
    step with Refines.JamAccount.request_erase_spec hs hH a h z ha as ⟨a3, ha3, hA3⟩
    exact ⟨by rw [hF, ha3], hA3⟩
  · have n2 : ¬ act = 2#u8 := fun e => by rw [e] at h1; simp at h1
    have e1 : act = 1#u8 := UScalar.eq_of_val_eq (by rw [h1]; rfl)
    simp only [n2, e1, ↓reduceIte, show ¬ (1#u8 = 2#u8) from by decide]
    step with Refines.JamAccount.request_erase_spec hs hH a h z ha as ⟨a3, ha3, hA3⟩
    step with sortedMap_remove_spec _ octets32 bytes octets32_keyRefines _ cloneTotal_vec_u8 a3.preimages h
      hA3.2 as ⟨rb, sm, _, hsm, hinv⟩
    refine ⟨?_, hA3.1, hinv⟩
    rw [hF]
    have hpre : (accountOf a3).preimages = (accountOf a).preimages := by
      rw [ha3, Spec.Account.requestErase_eq]; split <;> rfl
    rw [← hpre, ← ha3]
    simp only [accountOf, hsm, Option.some.injEq]
  · have e2 : act = 2#u8 := UScalar.eq_of_val_eq (by rw [h2]; rfl)
    simp only [e2, ↓reduceIte]
    have ht : 9 + 4 * (alloc.vec.Vec.deref t).val.length ≤ Usize.max := by
      rw [usize_max_of_h64 h64]; simp [alloc.vec.Vec.deref]; omega
    step with request_set_present_spec hs hH a h z (alloc.vec.Vec.deref t) ha hex ht as ⟨rb, a3, ha3, hA3⟩
    refine ⟨?_, hA3⟩
    rw [hF, ha3]; simp [alloc.vec.Vec.deref, Slice.from_val]

/-- `forget`'s checks and commit on $x$. -/
theorem forget_checked_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (x : ctx.Implications) (d : U32) (h : Std.Array U8 32#usize) (z slot period : U32) (hx : ImplInv x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.forget_checked hs x d h z slot period ⦃ r =>
      r.1.val = (Spec.Acc.forgetStep (implicationsOf x) d.val (octets32 h) z.val slot.val period.val).1 ∧
      implicationsOf r.2 = (Spec.Acc.forgetStep (implicationsOf x) d.val (octets32 h) z.val slot.val period.val).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.forget_checked Spec.Acc.forgetStep
  step with WP.spec_and (sortedMap_get_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1)
    (sortedMap_get_mem_u32 x.state.accounts d hx.1.1.1) as ⟨oa, hoa, hmem⟩
  have hget : (implicationsOf x).state.accounts.get? d.val = oa.map accountOf := by
    rw [hoa]; simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]
  rw [hget]
  cases oa with
  | none => step*; simp_all
  | some a =>
    obtain ⟨e, he, hea⟩ := hmem a rfl
    have hA : AcctInv a := hea ▸ hx.1.1.2 e he
    simp only [Option.map_some]
    step as ⟨zi, hzi⟩
    have hziv : zi.val = z.val := by rw [hzi, UScalar.cast_val_eq]; have := z.hBounds; simp [UScalarTy.numBits] at *; omega
    step with Refines.JamAccount.request_get_spec hs hH a h zi hA as ⟨o1, ho1⟩
    rw [hziv] at ho1
    step with forget_action_spec o1 slot period as ⟨act, t, hact, htl⟩
    rw [ho1] at hact
    have hc := forget_act_cases (accountOf a) (octets32 h) z slot period act t hact
    split
    · rename_i h3
      have : act.val = 3 := by rw [h3]; rfl
      rcases hc with ⟨_, hF⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · rw [hF]; step*
      all_goals omega
    · rename_i n3
      have n3' : act.val ≠ 3 := fun e => n3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hc' : (act.val = 0 ∧ Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val period.val =
            some ((accountOf a).requestErase (octets32 h) z.val)) ∨
          (act.val = 1 ∧ Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val period.val =
            some { (accountOf a).requestErase (octets32 h) z.val with preimages := (accountOf a).preimages.erase (octets32 h) }) ∨
          (act.val = 2 ∧ ((accountOf a).requestGet (octets32 h) z.val).isSome ∧
            Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val period.val =
              some ((accountOf a).requestSet (octets32 h) z.val (slotsOf t.val))) := by
        rcases hc with ⟨h', _⟩ | hc | hc | hc
        · exact absurd h' n3'
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
      have hsome : ∃ A', Spec.Acc.forgetAccount (accountOf a) (octets32 h) z.val slot.val period.val = some A' := by
        rcases hc' with ⟨_, hF⟩ | ⟨_, hF⟩ | ⟨_, _, hF⟩ <;> exact ⟨_, hF⟩
      obtain ⟨A', hA'⟩ := hsome
      rw [hA']
      dsimp only
      step with may_modify_spec x d hx as ⟨b, hb⟩
      rw [← hb]
      split
      · rename_i hbt
        simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step with sortedMap_get_mut_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1
          as ⟨o2, back, hg1, hg2, hg3, hg4⟩
        cases o2 with
        | none =>
          simp only [Option.map_none] at hg1
          rw [← hoa] at hg1; simp at hg1
        | some a1 =>
          obtain ⟨e1, he1, hea1⟩ := hg2 a1 rfl
          have hA1 : AcctInv a1 := hea1 ▸ hx.1.1.2 e1 he1
          have heq : a1 = a := by
            apply accountOf_injective a1 a hA1 hA
            have := hg1.trans hoa.symm
            simpa using this
          subst heq
          dsimp only
          step with forget_update_spec hs hH a1 h z slot period act t hA1 htl h64 hc' as ⟨a2, ha2, hA2⟩
          rw [hA'] at ha2
          simp only [Option.some.injEq] at ha2
          step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified d hx.2.2 (modified_cap x hx h64)
            as ⟨ss, hss, hssi⟩
          obtain ⟨hmap, hminv, hmem2⟩ := hg3 a2 rfl
          refine ⟨by simp [Spec.Acc.OK_eq, host.general.OK], ?_, ?_⟩
          · rw [Spec.Acc.putAcct_eq]
            simp only [implicationsOf, partialStateOf, accountsOf, hss, hmap, ha2]
            rfl
          · refine ⟨⟨⟨hminv, ?_⟩, hx.1.2⟩, hx.2.1, hssi⟩
            intro e' he'
            rcases hmem2 e' he' with hm | hv
            · exact hx.1.1.2 e' hm
            · rw [hv]; exact hA2
      · rename_i hbf
        have : b = false := by simpa using hbf
        simp only [this, Bool.not_false, ↓reduceIte]
        step*

/-- $\Omega_F$, `forget`. -/
theorem host_forget_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (params : jam_work.Params) (env : JAM.AccEnv) (henv : env.params = Bridge.Work.paramsOf params)
    (hslot : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_forget hs inst gas regs m slot params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.forget env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_forget
  step as ⟨o, ho⟩
  step as ⟨z, hz⟩
  step with charge_spec gas (some 3250#u64) 3250 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.forget_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step with REQUEST_LEN_BOUND_spec as ⟨lb, hlb⟩
    rw [reg9, ← hz, ← hlb]
    split
    · rename_i hge
      have : z.val ≥ lb.val := by scalar_tac
      simp only [ge_iff_le, this, ↓reduceIte]
      step*
      simp only [AgreesAcc, hostStatusOf, true_and, Spec.Acc.r7_eq]
      refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
    · rename_i hlt
      have hzl : ¬ z.val ≥ lb.val := by scalar_tac
      simp only [ge_iff_le, hzl, ↓reduceIte]
      rw [reg8, ← ho]
      step with read_mem_spec inst R hok m μ hR o 32#u64 h64 as ⟨oh, hoh⟩
      rw [Spec.Acc.readMem_eq] at hoh
      rw [Spec.Acc.accReadMem_eq]
      cases oh with
      | none =>
        simp only [Option.map_none] at hoh
        split at hoh
        · simp at hoh
        · rename_i hnr
          simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
      | some hv =>
        simp only [Option.map_some] at hoh
        split at hoh
        · rename_i hrd
          simp only [Option.some.injEq] at hoh
          simp only [hrd, ↓reduceIte]
          step with hash32_of_read μ o hv hoh as ⟨hh, hoct⟩
          step as ⟨w, hw⟩
          step with tgt_spec w c.x.id as ⟨dd, hdd⟩
          rw [reg7, ← hw, ← hoct, hslot, show env.params.expungePeriod = params.expunge_period.val by rw [henv]; rfl]
          have hid : (ctxOf c).1.id = c.x.id.val := rfl
          rw [hid, ← hdd]
          step as ⟨i1, hi1⟩
          have hi1v : i1.val = 2 ^ 32 - 1 := by
            rw [hi1, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
          split
          · rename_i hgt
            have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
            have hss : Spec.Acc.forgetStep (ctxOf c).1 dd.val (octets32 hh) z.val slot.val params.expunge_period.val =
                (JAM.Result.WHO, (ctxOf c).1) := by
              unfold Spec.Acc.forgetStep
              rw [show (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts from rfl,
                accounts_get_large _ _ hD]
            rw [hss]
            step*
            simp only [AgreesAcc, hostStatusOf, true_and]
            refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
          · rename_i hle
            have hD : dd.val < 2 ^ 32 := by scalar_tac
            step as ⟨d1, hd1⟩
            have hd1v : d1.val = dd.val := by
              rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
            step as ⟨z1, hz1⟩
            have hz1v : z1.val = z.val := by
              rw [hz1, UScalar.cast_val_eq]
              rw [hlb, Spec.Acc.requestLenBound_eq] at hzl
              exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
            step with forget_checked_spec hs hH c.x d1 hh z1 slot params.expunge_period hc.1 h64 as ⟨rr, hr1, hr2, hr3⟩
            rw [hd1v, hz1v] at hr1 hr2
            obtain ⟨r1, x'⟩ := rr
            simp only at hr1 hr2 hr3 ⊢
            step as ⟨regs1, hregs1⟩
            simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
            refine ⟨⟨by rw [hregs1, regsOf_set7, hr1]; rfl, hR, ?_⟩, ⟨hr3, hc.2⟩⟩
            simp only [ctxOf] at hr2 ⊢
            rw [hr2]
        · simp at hoh

/-! ## `SelfInv` and `BalanceBound` are kept -/

/-- `query` returns `SelfInv` and `BalanceBound` (it changes no context). -/
theorem host_query_keeps {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (c : ctx.AccCtx)
    (hc : CtxInv c) (hself : SelfInv c.x) (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_query hs inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.query gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_query_spec hs hH inst R hok gas regs m μ hR c hc hself h64)
  rintro r ⟨hA, hC⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.query_keeps gas.val (regsOf regs) μ (ctxOf c) hself

/-- `solicit` returns `SelfInv` and `BalanceBound`. -/
theorem host_solicit_keeps {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (env : JAM.AccEnv) (henv : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c) (hcap : XCap c.x)
    (hself : SelfInv c.x) (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_solicit hs inst gas regs m slot c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.solicit env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_solicit_spec hs hH inst R hok gas regs m μ hR slot env henv c hc hcap h64)
  rintro r ⟨hA, hC⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.solicit_keeps env gas.val (regsOf regs) μ (ctxOf c) hself

/-- `forget` returns `SelfInv` and `BalanceBound`. -/
theorem host_forget_keeps {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (params : jam_work.Params) (env : JAM.AccEnv) (henv : env.params = Bridge.Work.paramsOf params)
    (hslot : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c)
    (hself : SelfInv c.x) (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_forget hs inst gas regs m slot params c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.forget env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_forget_spec hs hH inst R hok gas regs m μ hR slot params env henv hslot c hc h64)
  rintro r ⟨hA, hC⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.forget_keeps env gas.val (regsOf regs) μ (ctxOf c) hself

/-! ## Witnesses: the model hash on the page memory -/

theorem host_query_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (c : ctx.AccCtx) (hc : CtxInv c) (hself : SelfInv c.x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_query Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.query gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_query_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR c hc hself h64


/-- `host_query_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_query_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (c : ctx.AccCtx) (hc : CtxInv c) (hself : SelfInv c.x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_query jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.query gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_query_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR c hc hself h64
theorem host_solicit_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (slot : U32) (env : JAM.AccEnv) (henv : env.slot = slot.val)
    (c : ctx.AccCtx) (hc : CtxInv c) (hcap : XCap c.x) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_solicit Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m slot c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.solicit env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_solicit_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR slot env henv c hc
    hcap h64


/-- `host_solicit_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_solicit_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (slot : U32) (env : JAM.AccEnv) (henv : env.slot = slot.val)
    (c : ctx.AccCtx) (hc : CtxInv c) (hcap : XCap c.x) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_solicit jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m slot c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.solicit env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_solicit_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR slot env henv c hc
    hcap h64
theorem host_forget_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (slot : U32) (params : jam_work.Params) (env : JAM.AccEnv)
    (henv : env.params = Bridge.Work.paramsOf params) (hslot : env.slot = slot.val)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_forget Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m slot params c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.forget env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_forget_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR slot params env
    henv hslot c hc h64


/-- `host_forget_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_forget_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (slot : U32) (params : jam_work.Params) (env : JAM.AccEnv)
    (henv : env.params = Bridge.Work.paramsOf params) (hslot : env.slot = slot.val)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_forget jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m slot params c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.forget env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_forget_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR slot params env
    henv hslot c hc h64
end Refines.JamAccumulate
