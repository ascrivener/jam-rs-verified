import Refines.JamAccumulate.Privileged
import Spec.JamAccumulate.Account
import Refines.JamHash.Blake2b

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

/-- A strictly ascending list of naturals, all in `[lo, N)`, has at most `N - lo` entries. -/
theorem length_le_of_asc_nat : ∀ (l : List Nat) (lo N : Nat),
    l.Pairwise (· < ·) → (∀ x ∈ l, lo ≤ x ∧ x < N) → l.length ≤ N - lo
  | [], _, _, _, _ => Nat.zero_le _
  | x :: xs, lo, N, hp, hb => by
    rw [List.pairwise_cons] at hp
    have hx := hb x (by simp)
    have ih := length_le_of_asc_nat xs (x + 1) N hp.2 (fun y hy =>
      ⟨hp.1 y hy, (hb y (by simp [hy])).2⟩)
    simp only [List.length_cons]; omega

/-- A `SortedSet` of `u32`s (strictly ascending) has at most $2^{32}$ entries. -/
theorem sortedSet_u32_length (s : jam_collections.SortedSet Std.U32)
    (h : Bridge.JamCollections.SetInv Bridge.JamCollections.u32Nat s) : s.val.length ≤ 2 ^ 32 := by
  have := length_le_of_asc_nat (s.val.map Bridge.JamCollections.u32Nat) 0 (2 ^ 32)
    (by
      unfold Bridge.JamCollections.SetInv Spec.Collections.Asc at h
      exact h.imp (fun hab => by simpa [Nat.compare_eq_lt] using hab))
    (by
      intro x hx; simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨Nat.zero_le _, by have := y.hBounds; simpa [Bridge.JamCollections.u32Nat, UScalarTy.numBits] using this⟩)
  simpa using this

/-- A `SortedMap` keyed by `u32` (strictly ascending keys) has at most $2^{32}$ entries. -/
theorem sortedMap_u32_length {V : Type} (m : jam_collections.SortedMap Std.U32 V)
    (h : Bridge.JamCollections.MapInv Bridge.JamCollections.u32Nat m) : m.val.length ≤ 2 ^ 32 := by
  have := length_le_of_asc_nat (m.val.map (fun e => Bridge.JamCollections.u32Nat e.key)) 0 (2 ^ 32)
    (by
      unfold Bridge.JamCollections.MapInv Spec.Collections.Asc at h
      exact h.imp (fun hab => by simpa [Nat.compare_eq_lt] using hab))
    (by
      intro x hx; simp only [List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨Nat.zero_le _, by have := y.key.hBounds; simpa [Bridge.JamCollections.u32Nat, UScalarTy.numBits] using this⟩)
  simpa using this

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

theorem hash32_loop_spec (b : Slice U8) (k : Std.Array U8 32#usize) (j : Usize)
    (hb : 32 ≤ b.val.length) (hj : j.val ≤ 32) :
    host.accumulate.hash32_loop b k j ⦃ r => r.val = k.val.take j.val ++ (b.val.take 32).drop j.val ⦄ := by
  unfold host.accumulate.hash32_loop
  split
  · step*
    rw [r_post, j1_post, a_post]
    apply List.ext_getElem
    · simp; omega
    · intro x h1 h2
      simp only [Std.Array.set_val_eq, List.getElem_append, List.length_take, List.length_set,
        List.getElem_take, List.getElem_set, List.getElem_drop, i_post]
      simp at h1 h2 ⊢
      split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
  · have : j.val = 32 := by scalar_tac
    simp [this]
termination_by 32 - j.val
decreasing_by scalar_tac

/-- `hash32`: the first 32 octets of `b`, as an array. -/
@[step] theorem hash32_spec (b : Slice U8) (hb : 32 ≤ b.val.length) :
    host.accumulate.hash32 b ⦃ r => r.val = b.val.take 32 ⦄ := by
  unfold host.accumulate.hash32
  step with hash32_loop_spec b _ 0#usize hb (by simp) as ⟨r, hr⟩
  simpa using hr

/-- `contains` on the accounts, read through the bridge. -/
theorem accounts_contains_spec (x : ctx.Implications) (d : U32) (hx : ImplInv x) :
    jam_collections.SortedMap.contains jam_collections.U32.Insts.Jam_collectionsKey x.state.accounts d ⦃ b =>
      b = ((implicationsOf x).state.accounts.get? d.val).isSome ⦄ := by
  step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1 as ⟨b, hb⟩
  rw [hb]
  simp only [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat,
    Std.ExtTreeMap.isSome_getElem?_eq_contains]

/-- The modified set can take one more service: a strictly ascending set of `u32`s has at most
    $2^{32}$ entries, below `usize::MAX` on a 64-bit target. -/
theorem modified_cap (x : ctx.Implications) (hx : ImplInv x) (h64 : 2 ^ 32 < Usize.max) :
    x.modified.val.length < Usize.max :=
  Nat.lt_of_le_of_lt (sortedSet_u32_length x.modified hx.2.2) h64

/-- Updating an existing account through `get_mut` and marking it modified: the bridged result is
    `putAcct` of the bridged update, and the invariants hold. -/
theorem put_account_spec (x : ctx.Implications) (d : U32) (hx : ImplInv x) (h64 : 2 ^ 32 < Usize.max)
    (f : jam_account.ServiceAccount → jam_account.ServiceAccount)
    (hf : ∀ a, AcctInv a → AcctInv (f a)) (A : JAM.ServiceAccount)
    (hA : (implicationsOf x).state.accounts.get? d.val = some A) :
    (do
      let (o, back) ← jam_collections.SortedMap.get_mut jam_collections.U32.Insts.Jam_collectionsKey
        x.state.accounts d
      match o with
      | none => do
        let i ← host.general.WHO
        ok (i, { x with state := { x.state with accounts := back none } })
      | some a => do
        let ss ← jam_collections.SortedSet.insert jam_collections.U32.Insts.Jam_collectionsKey x.modified d
        ok (host.general.OK, { x with state := { x.state with accounts := back (some (f a)) }, modified := ss }))
    ⦃ r => r.1 = host.general.OK ∧ (∃ a, accountOf a = A ∧ AcctInv a ∧
        implicationsOf r.2 = JAM.AccHost.putAcct (implicationsOf x) d.val (accountOf (f a))) ∧ ImplInv r.2 ⦄ := by
  step with sortedMap_get_mut_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1
    as ⟨o, back, hg1, hg2, hg3, hg4⟩
  have hget : (implicationsOf x).state.accounts.get? d.val = (sortedMap u32Nat accountOf x.state.accounts)[u32Nat d]? := by
    simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]
  cases o with
  | none => rw [hget, ← hg1] at hA; simp at hA
  | some a =>
    obtain ⟨e, he, hea⟩ := hg2 a rfl
    have hAi : AcctInv a := hea ▸ hx.1.1.2 e he
    dsimp only
    step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified d hx.2.2 (modified_cap x hx h64)
      as ⟨ss, hss, hssi⟩
    obtain ⟨hmap, hminv, hmem2⟩ := hg3 (f a) rfl
    refine ⟨⟨a, ?_, hAi, ?_⟩, ?_⟩
    · rw [hget, ← hg1] at hA; simpa using hA
    · rw [Spec.Acc.putAcct_eq]
      simp only [implicationsOf, partialStateOf, accountsOf, hss, hmap]
      rfl
    · refine ⟨⟨⟨hminv, ?_⟩, hx.1.2⟩, hx.2.1, hssi⟩
      intro e' he'
      rcases hmem2 e' he' with hm | hv
      · exact hx.1.1.2 e' hm
      · rw [hv]; exact hf a hAi

/-- `upgrade`'s checks and update on $x$. -/
theorem upgrade_checked_spec (x : ctx.Implications) (d : U32) (h : Std.Array U8 32#usize) (g mg : U64)
    (hx : ImplInv x) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.upgrade_checked x d h g mg ⦃ r =>
      r.1.val = (Spec.Acc.upgradeStep (implicationsOf x) d.val (octets32 h) g.val mg.val).1 ∧
      implicationsOf r.2 = (Spec.Acc.upgradeStep (implicationsOf x) d.val (octets32 h) g.val mg.val).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.upgrade_checked Spec.Acc.upgradeStep
  step with accounts_contains_spec x d hx as ⟨b, hb⟩
  cases hA : (implicationsOf x).state.accounts.get? d.val with
  | none =>
    rw [hA] at hb; simp only [Option.isSome_none] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    step*
  | some A =>
    rw [hA] at hb; simp only [Option.isSome_some] at hb
    simp only [hb, ↓reduceIte]
    step with may_modify_spec x d hx as ⟨b1, hb1⟩
    rw [← hb1]
    split
    · rename_i hbt
      simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_mono (put_account_spec x d hx h64
        (fun a => { a with code_hash := h, min_acc_gas := g, min_memo_gas := mg })
        (fun a ha => ha) A hA)
      rintro r ⟨hr1, ⟨a, haA, _, hr2⟩, hr3⟩
      refine ⟨by rw [hr1, Spec.Acc.OK_eq]; simp [host.general.OK], ?_, hr3⟩
      rw [hr2, ← haA]; rfl
    · rename_i hbf
      have : b1 = false := by simpa using hbf
      simp only [this, Bool.not_false, ↓reduceIte]
      step*

/-- `upgrade` (Ω_U) on the context. -/
theorem host_upgrade_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_upgrade inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.upgrade gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_upgrade
  step as ⟨o, ho⟩
  step as ⟨g, hg⟩
  step as ⟨mg, hmg⟩
  step with charge_spec gas (some 1028#u64) 1028 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.upgrade_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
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
        step as ⟨w, hw⟩
        step with tgt_spec w c.x.id as ⟨dd, hdd⟩
        rw [reg7, reg9, reg10, ← hw, ← hg, ← hmg]
        have hid : (ctxOf c).1.id = c.x.id.val := rfl
        rw [hid, ← hdd]
        step as ⟨i1, hi1⟩
        have hi1v : i1.val = 2 ^ 32 - 1 := by
          rw [hi1, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
        split
        · rename_i hgt
          have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
          have hus : Spec.Acc.upgradeStep (ctxOf c).1 dd.val (μ.readN o.val 32) g.val mg.val =
              (JAM.Result.WHO, (ctxOf c).1) := by
            unfold Spec.Acc.upgradeStep
            rw [show (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts from rfl,
              accounts_get_large _ _ hD]
          rw [hus]
          step*
          simp only [AgreesAcc, hostStatusOf, true_and]
          refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
        · rename_i hle
          have hD : dd.val < 2 ^ 32 := by scalar_tac
          step as ⟨d1, hd1⟩
          have hd1v : d1.val = dd.val := by
            rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
          have hl32 : 32 ≤ (alloc.vec.Vec.deref hv).val.length := by
            have hl := congrArg List.length hoh
            simp only [bytes, List.length_map, Spec.Pvm.length_readN] at hl
            simp [alloc.vec.Vec.deref]; omega
          step with hash32_spec (alloc.vec.Vec.deref hv) hl32 as ⟨hh, hhh⟩
          have hoct : octets32 hh = μ.readN o.val 32 := by
            have hl := congrArg List.length hoh
            simp only [bytes, List.length_map, Spec.Pvm.length_readN] at hl
            rw [← hoh]
            unfold octets32
            rw [hhh]
            simp only [bytes, alloc.vec.Vec.deref, List.map_take]
            simp only [Slice.from_val]
            exact List.take_of_length_le (by simp only [List.length_map]; omega)
          step with upgrade_checked_spec c.x d1 hh g mg hc.1 h64 as ⟨rr, hr1, hr2, hr3⟩
          rw [hoct, hd1v] at hr1 hr2
          obtain ⟨r1, x'⟩ := rr
          simp only at hr1 hr2 hr3 ⊢
          step as ⟨regs1, hregs1⟩
          simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
          refine ⟨⟨by rw [hregs1, regsOf_set7, hr1]; rfl, hR, ?_⟩, ⟨hr3, hc.2⟩⟩
          simp only [ctxOf] at hr2 ⊢
          rw [hr2]
      · simp at hoh

/-- `get` on the accounts, read through the bridge. -/
theorem accounts_get_spec (x : ctx.Implications) (d : U32) (hx : ImplInv x) :
    jam_collections.SortedMap.get jam_collections.U32.Insts.Jam_collectionsKey x.state.accounts d ⦃ o =>
      o.map accountOf = (implicationsOf x).state.accounts.get? d.val ⦄ := by
  step with sortedMap_get_spec _ u32Nat accountOf u32_keyRefines x.state.accounts d hx.1.1.1 as ⟨o, ho⟩
  rw [ho]; simp [implicationsOf, partialStateOf, accountsOf, Std.ExtTreeMap.get?_eq_getElem?, u32Nat]

/-- `supervisor`'s checks and update on $x$. -/
theorem supervisor_checked_spec (x : ctx.Implications) (d u : U32) (hx : ImplInv x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.supervisor_checked x d u ⦃ r =>
      r.1.val = (Spec.Acc.supervisorStep (implicationsOf x) d.val u.val).1 ∧
      implicationsOf r.2 = (Spec.Acc.supervisorStep (implicationsOf x) d.val u.val).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.supervisor_checked Spec.Acc.supervisorStep
  step with accounts_contains_spec x d hx as ⟨b, hb⟩
  cases hA : (implicationsOf x).state.accounts.get? d.val with
  | none =>
    rw [hA] at hb; simp only [Option.isSome_none] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    step*
  | some A =>
    rw [hA] at hb; simp only [Option.isSome_some] at hb
    simp only [hb, ↓reduceIte]
    step with accounts_get_spec x u hx as ⟨ou, hou⟩
    rw [← hou]
    cases ou with
    | none => step*; simp_all
    | some ua =>
      simp only [Option.map_some]
      step with Refines.JamAccount.effective_supervisor_spec x.state.accounts d hx.1.1.1 as ⟨es, hes⟩
      have hacc : (implicationsOf x).state.accounts = accountsOf x.state.accounts := rfl
      have hid : (implicationsOf x).id = x.id.val := rfl
      rw [hacc, hid, ← hes]
      split
      · rename_i hne
        have : x.id.val ≠ es.val := fun e => (by simpa using hne : x.id ≠ es) (UScalar.eq_of_val_eq e)
        simp only [this, ne_eq, not_false_eq_true, ↓reduceIte]
        step*
      · rename_i heq
        have : x.id.val = es.val := by simp at heq; rw [heq]
        simp only [this, ne_eq, not_true_eq_false, ↓reduceIte]
        apply WP.spec_mono (put_account_spec x d hx h64
          (fun a => { a with supervisor := u, supervisor_created := ua.created })
          (fun a ha => ha) A hA)
        rintro r ⟨hr1, ⟨a, haA, _, hr2⟩, hr3⟩
        refine ⟨by rw [hr1, Spec.Acc.OK_eq]; simp [host.general.OK], ?_, hr3⟩
        rw [hr2, ← haA]; rfl

/-- `supervisor` (Ω_V) on the context. -/
theorem host_supervisor_spec (gas : U64) (regs : Std.Array U64 13#usize) (μ : PVM.Memory)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_supervisor gas regs c ⦃ r =>
      hostStatusOf r.1.1 = (JAM.AccHost.supervisor gas.val (regsOf regs) μ (ctxOf c)).status ∧
      r.1.2.val = (JAM.AccHost.supervisor gas.val (regsOf regs) μ (ctxOf c)).gas ∧
      regsOf r.2.1 = (JAM.AccHost.supervisor gas.val (regsOf regs) μ (ctxOf c)).regs ∧
      (JAM.AccHost.supervisor gas.val (regsOf regs) μ (ctxOf c)).mem = μ ∧
      ctxOf r.2.2 = (JAM.AccHost.supervisor gas.val (regsOf regs) μ (ctxOf c)).ctx ∧ CtxInv r.2.2 ⦄ := by
  unfold host.accumulate.host_supervisor
  step with charge_spec gas (some 1000#u64) 1000 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.supervisor_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [hostStatusOf, hc]
  | some left =>
    dsimp only
    step as ⟨w, hw⟩
    step with tgt_spec w c.x.id as ⟨dd, hdd⟩
    step as ⟨w2, hw2⟩
    step with tgt_spec w2 c.x.id as ⟨uu, huu⟩
    rw [reg7, reg8, ← hw, ← hw2]
    have hid : (ctxOf c).1.id = c.x.id.val := rfl
    rw [hid, ← hdd, ← huu]
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 2 ^ 32 - 1 := by
      rw [hi2, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax]
    have hacc : (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts := rfl
    split
    · rename_i hgt
      have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
      have hs : Spec.Acc.supervisorStep (ctxOf c).1 dd.val uu.val = (JAM.Result.WHO, (ctxOf c).1) := by
        unfold Spec.Acc.supervisorStep; rw [hacc, accounts_get_large _ _ hD]
      rw [hs]
      step*
      simp_all [regsOf_set7, hostStatusOf]
    · rename_i hle
      step as ⟨i5, hi5⟩
      have hi5v : i5.val = 2 ^ 32 - 1 := by
        rw [hi5, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax]
      split
      · rename_i hgt
        have hU : 2 ^ 32 ≤ uu.val := by scalar_tac
        have hs : Spec.Acc.supervisorStep (ctxOf c).1 dd.val uu.val = (JAM.Result.WHO, (ctxOf c).1) := by
          unfold Spec.Acc.supervisorStep; rw [hacc, accounts_get_large _ uu.val hU]
          split <;> simp_all
        rw [hs]
        step*
        simp_all [regsOf_set7, hostStatusOf]
      · rename_i hle2
        step as ⟨d1, hd1⟩
        step as ⟨u1, hu1⟩
        have hd1v : d1.val = dd.val := by
          rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
        have hu1v : u1.val = uu.val := by
          rw [hu1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
        step with supervisor_checked_spec c.x d1 u1 hc.1 h64 as ⟨rr, hr1, hr2, hr3⟩
        rw [hd1v, hu1v] at hr1 hr2
        obtain ⟨r1, x'⟩ := rr
        simp only at hr1 hr2 hr3 ⊢
        step as ⟨regs1, hregs1⟩
        refine ⟨rfl, by rw [hregs1, regsOf_set7, hr1]; rfl, ?_, ⟨hr3, hc.2⟩⟩
        simp only [ctxOf] at hr2 ⊢
        rw [hr2]

/-- In an accounts map with ascending keys, the bridged lookup at an entry's id is that entry. -/
theorem accounts_id_getElem?_iff (m : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hm : MapInv u32Nat m) (k : Nat) (v : jam_account.ServiceAccount) :
    (sortedMap u32Nat id m)[k]? = some v ↔ ∃ e ∈ m.val, e.key.val = k ∧ e.value = v := by
  have hdist : (m.val.map (entry u32Nat id)).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    unfold MapInv Spec.Collections.Asc at hm
    rw [List.pairwise_map] at hm ⊢
    exact hm.imp (fun h => by simp only [entry] at *; rw [h]; simp)
  constructor
  · intro h
    by_cases hk : ((m.val.map (entry u32Nat id)).map Prod.fst).contains k = true
    · have hex : ∃ e ∈ m.val, u32Nat e.key = k := by
        simp only [List.map_map, List.contains_eq_any_beq, List.any_eq_true, List.mem_map,
          Function.comp_apply, beq_iff_eq] at hk
        obtain ⟨a, ⟨e, he, hpe⟩, hak⟩ := hk
        exact ⟨e, he, by simp only [entry] at hpe; omega⟩
      obtain ⟨e, he, hek⟩ := hex
      subst hek
      have := Std.ExtTreeMap.getElem?_ofList_of_mem (cmp := compare) (k := u32Nat e.key) (k' := u32Nat e.key)
        (Nat.compare_eq_eq.mpr rfl) hdist (List.mem_map.mpr ⟨e, he, rfl⟩)
      simp only [sortedMap] at h
      rw [this] at h
      exact ⟨e, he, rfl, by simpa [entry] using h⟩
    · simp only [Bool.not_eq_true] at hk
      simp only [sortedMap] at h
      rw [Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false hk] at h
      simp at h
  · rintro ⟨e, he, rfl, rfl⟩
    exact Std.ExtTreeMap.getElem?_ofList_of_mem (Nat.compare_eq_eq.mpr rfl) hdist (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- After `remove`, every account left was an account before. -/
theorem accounts_remove_sub (m r : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hm : MapInv u32Nat m) (hr : MapInv u32Nat r) (k : Nat)
    (h : sortedMap u32Nat id r = (sortedMap u32Nat id m).erase k) :
    ∀ e ∈ r.val, ∃ e' ∈ m.val, e'.value = e.value := by
  intro e he
  have h1 := (accounts_id_getElem?_iff r hr e.key.val e.value).mpr ⟨e, he, rfl, rfl⟩
  rw [h, Std.ExtTreeMap.getElem?_erase] at h1
  split at h1
  · simp at h1
  · obtain ⟨e', he', _, hv⟩ := (accounts_id_getElem?_iff m hm _ _).mp h1
    exact ⟨e', he', hv⟩

theorem eject_refused_spec (x : ctx.Implications) (d created items slot : U32) (hx : ImplInv x) :
    host.accumulate.eject_refused x d created items slot ⦃ b =>
      b = decide (d.val = x.id.val ∨ x.id.val ≠ JAM.effectiveSupervisor (accountsOf x.state.accounts) d.val ∨
        created.val = slot.val ∨ items.val ≠ 0) ⦄ := by
  unfold host.accumulate.eject_refused
  split
  · rename_i h; simp [h]
  · rename_i h
    have h' : d.val ≠ x.id.val := fun e => h (UScalar.eq_of_val_eq e)
    step with Refines.JamAccount.effective_supervisor_spec x.state.accounts d hx.1.1.1 as ⟨es, hes⟩
    rw [← hes]
    split
    · rename_i hne
      have : x.id.val ≠ es.val := fun e => (by simpa using hne : x.id ≠ es) (UScalar.eq_of_val_eq e)
      simp [this]
    · rename_i heq
      have hxe : x.id.val = es.val := by simp at heq; rw [heq]
      split
      · rename_i hc; simp [hc]
      · rename_i hc
        have : created.val ≠ slot.val := fun e => hc (UScalar.eq_of_val_eq e)
        have hi : (items != 0#u32) = decide (items.val ≠ 0) := by
          by_cases hz : items.val = 0
          · have : items = 0#u32 := UScalar.eq_of_val_eq (by simpa using hz)
            simp [this]
          · have : items ≠ 0#u32 := fun e => hz (by rw [e]; rfl)
            simp [this, hz]
        rw [hi]
        simp only [WP.spec_ok]
        congr 1
        apply propext
        constructor
        · intro hz; exact Or.inr (Or.inr (Or.inr hz))
        · rintro (h1 | h2 | h3 | h4)
          · exact absurd h1 h'
          · exact absurd hxe h2
          · exact absurd h3 this
          · exact h4

/-- After `insert k v`, every account was an account before, or is `v`. -/
theorem accounts_insert_sub (m r : jam_collections.SortedMap U32 jam_account.ServiceAccount)
    (hm : MapInv u32Nat m) (hr : MapInv u32Nat r) (k : Nat) (v : jam_account.ServiceAccount)
    (h : sortedMap u32Nat id r = (sortedMap u32Nat id m).insert k v) :
    ∀ e ∈ r.val, (∃ e' ∈ m.val, e'.value = e.value) ∨ e.value = v := by
  intro e he
  have h1 := (accounts_id_getElem?_iff r hr e.key.val e.value).mpr ⟨e, he, rfl, rfl⟩
  rw [h, Std.ExtTreeMap.getElem?_insert] at h1
  split at h1
  · right; simp at h1; exact h1.symm
  · left
    obtain ⟨e', he', _, hv⟩ := (accounts_id_getElem?_iff m hm _ _).mp h1
    exact ⟨e', he', hv⟩

theorem sat_add_val (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    (core.num.U64.saturating_add a b).val = a.val + b.val := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add]
  show (BitVec.ofNat 64 (min (UScalar.max .U64) (a.val + b.val))).toNat = _
  simp only [BitVec.toNat_ofNat, UScalar.max, UScalarTy.numBits]
  rw [Nat.min_eq_right (by omega)]
  exact Nat.mod_eq_of_lt h

theorem cloneTotal_account : CloneTotal jam_account.ServiceAccount.Insts.CoreCloneClone :=
  fun a => by rw [Refines.JamAccumulate.cloneId_account a]; simp

/-- `eject`'s checks and update on $x$. -/
theorem eject_checked_spec (x : ctx.Implications) (d slot : U32) (hx : ImplInv x) (hs : SelfInv x)
    (hbal : Spec.Acc.BalanceBound (implicationsOf x).state.accounts) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.eject_checked x d slot ⦃ r =>
      r.1.val = (Spec.Acc.ejectStep (implicationsOf x) d.val slot.val).1 ∧
      implicationsOf r.2 = (Spec.Acc.ejectStep (implicationsOf x) d.val slot.val).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.eject_checked Spec.Acc.ejectStep
  step with accounts_get_spec x d hx as ⟨od, hod⟩
  rw [← hod]
  cases od with
  | none => step*; simp_all
  | some da =>
    simp only [Option.map_some]
    step with eject_refused_spec x d da.created da.items slot hx as ⟨b, hb⟩
    have hacc : (implicationsOf x).state.accounts = accountsOf x.state.accounts := rfl
    have hid : (implicationsOf x).id = x.id.val := rfl
    have hcond : (d.val = (implicationsOf x).id ∨
        (implicationsOf x).id ≠ JAM.effectiveSupervisor (implicationsOf x).state.accounts d.val ∨
        (accountOf da).created = slot.val ∨ (accountOf da).items ≠ 0) ↔ b = true := by
      rw [hb, hacc, hid]; simp [accountOf]
    split
    · rename_i hbt
      rw [if_pos (hcond.mpr hbt)]
      step*
    · rename_i hbf
      have hbf' : b = false := by simpa using hbf
      rw [if_neg (fun h => by rw [hcond.mp h] at hbf'; simp at hbf')]
      unfold SelfInv at hs
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp hs
      step with WP.spec_and (accounts_get_spec x x.id hx) (sortedMap_get_mem_u32 x.state.accounts x.id hx.1.1.1)
        as ⟨om, hom, hmem⟩
      cases om with
      | none => rw [hS] at hom; simp at hom
      | some a =>
        simp only [Option.map_some, Option.some.injEq] at hom
        dsimp only
        have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone a = ok a :=
          Refines.JamAccumulate.cloneId_account a
        step with (show jam_account.ServiceAccount.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ from by
          rw [hcl]; simp) as ⟨me, hme⟩
        subst hme
        have hne : d.val ≠ x.id.val := by
          intro h; apply hbf; rw [← hcond]; exact Or.inl (by rw [hid]; exact h)
        have hdget : (implicationsOf x).state.accounts.get? d.val = some (accountOf da) := by
          rw [← hod]; rfl
        have hle := Spec.Acc.eject_credit_le (implicationsOf x) d.val S (accountOf da)
          (by rw [hid]; exact hne) (by rw [hid]; exact hS) hdget
        unfold Spec.Acc.BalanceBound at hbal
        have hSa : S = accountOf me := by rw [hS] at hom; simpa using hom.symm
        rw [hSa] at hle
        simp only [accountOf] at hle
        have hs1 := sat_add_val me.balance da.balance (by omega)
        have hs2 := sat_add_val (core.num.U64.saturating_add me.balance da.balance) da.supervisor_balance
          (by rw [hs1]; omega)
        simp only [lift]
        generalize hi1 : core.num.U64.saturating_add (core.num.U64.saturating_add me.balance da.balance)
          da.supervisor_balance = i1
        have hi1v : i1.val = me.balance.val + da.balance.val + da.supervisor_balance.val := by
          rw [← hi1, hs2, hs1]
        step with WP.spec_and
          (sortedMap_remove_spec _ u32Nat accountOf u32_keyRefines _ cloneTotal_account x.state.accounts d hx.1.1.1)
          (sortedMap_remove_spec _ u32Nat id u32_keyRefines _ cloneTotal_account x.state.accounts d hx.1.1.1)
          as ⟨rb, sm, _, hsm, hsmi, _, hsm', _⟩
        have hsub := accounts_remove_sub x.state.accounts sm hx.1.1.1 hsmi _ hsm'
        have hcap : sm.val.length < Usize.max := Nat.lt_of_le_of_lt (sortedMap_u32_length sm hsmi) h64
        rw [hi1]
        step with WP.spec_and
          (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines sm x.id { me with balance := i1 } hsmi hcap)
          (sortedMap_insert_spec _ u32Nat id u32_keyRefines sm x.id { me with balance := i1 } hsmi hcap)
          as ⟨sm1, hsm1, hsm1i, hsm1', _⟩
        have hsub1 := accounts_insert_sub sm sm1 hsmi hsm1i _ _ hsm1'
        step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified d hx.2.2 (modified_cap x hx h64)
          as ⟨ss, hss, hssi⟩
        step with sortedSet_insert_spec _ u32Nat u32_keyRefines ss x.id hssi
          (Nat.lt_of_le_of_lt (sortedSet_u32_length ss hssi) h64) as ⟨ss1, hss1, hss1i⟩
        have hA : AcctInv me := by
          obtain ⟨e, he, hev⟩ := hmem me rfl
          exact hev ▸ hx.1.1.2 e he
        refine ⟨by simp [Spec.Acc.OK_eq, host.general.OK], ?_, ?_⟩
        · have hself : (implicationsOf x).self = accountOf me := by
            rw [Spec.Acc.self_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?, hid, hS, hSa]
            rfl
          simp only [hself]
          simp only [implicationsOf, partialStateOf, accountsOf, hsm1, hsm, hss1, hss]
          simp [accountOf, hi1v, u32Nat]
        · refine ⟨⟨⟨hsm1i, ?_⟩, hx.1.2⟩, hx.2.1, hss1i⟩
          intro e he
          rcases hsub1 e he with ⟨e', he', hv⟩ | hv
          · obtain ⟨e'', he'', hv'⟩ := hsub e' he'
            rw [← hv, ← hv']; exact hx.1.1.2 e'' he''
          · rw [hv]; exact hA

/-- `eject` (Ω_J) on the context, at the timeslot `slot`. Besides agreeing with jam-lean, it keeps
    $x_s$ an account (`SelfInv`) and the total balance (`BalanceBound`). -/
theorem host_eject_spec (gas : U64) (regs : Std.Array U64 13#usize) (μ : PVM.Memory) (slot : U32)
    (env : JAM.AccEnv) (henv : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c)
    (hself : SelfInv c.x) (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_eject gas regs slot c ⦃ r =>
      hostStatusOf r.1.1 = (JAM.AccHost.eject env gas.val (regsOf regs) μ (ctxOf c)).status ∧
      r.1.2.val = (JAM.AccHost.eject env gas.val (regsOf regs) μ (ctxOf c)).gas ∧
      regsOf r.2.1 = (JAM.AccHost.eject env gas.val (regsOf regs) μ (ctxOf c)).regs ∧
      (JAM.AccHost.eject env gas.val (regsOf regs) μ (ctxOf c)).mem = μ ∧
      ctxOf r.2.2 = (JAM.AccHost.eject env gas.val (regsOf regs) μ (ctxOf c)).ctx ∧ CtxInv r.2.2 ∧
      SelfInv r.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2).1.state.accounts ⦄ := by
  unfold host.accumulate.host_eject
  step with charge_spec gas (some 458#u64) 458 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.eject_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [hostStatusOf, hc, hself, hbal]
  | some left =>
    dsimp only
    step as ⟨d, hd⟩
    rw [reg7, ← hd, henv]
    step as ⟨i, hi⟩
    have hiv : i.val = 2 ^ 32 - 1 := by
      rw [hi, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax]
    have hacc : (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts := rfl
    split
    · rename_i hgt
      have hD : 2 ^ 32 ≤ d.val := by scalar_tac
      have hs : Spec.Acc.ejectStep (ctxOf c).1 d.val slot.val = (JAM.Result.WHO, (ctxOf c).1) := by
        unfold Spec.Acc.ejectStep; rw [hacc, accounts_get_large _ _ hD]
      rw [hs]
      step*
      simp_all [regsOf_set7, hostStatusOf]
    · rename_i hle
      step as ⟨d1, hd1⟩
      have hd1v : d1.val = d.val := by
        rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
      step with eject_checked_spec c.x d1 slot hc.1 hself hbal h64 as ⟨rr, hr1, hr2, hr3⟩
      rw [hd1v] at hr1 hr2
      obtain ⟨r1, x'⟩ := rr
      simp only at hr1 hr2 hr3 ⊢
      step as ⟨regs1, hregs1⟩
      have hself' := Spec.Acc.ejectStep_self (implicationsOf c.x) d.val slot.val hself
      have htot := Spec.Acc.ejectStep_total (implicationsOf c.x) d.val slot.val
        ((implicationsOf c.x).state.accounts.get? c.x.id.val |>.get hself) (Option.some_get hself).symm
      rw [← hr2] at hself' htot
      refine ⟨rfl, by rw [hregs1, regsOf_set7, hr1]; rfl, ?_, ⟨hr3, hc.2⟩, ?_, ?_⟩
      · simp only [ctxOf] at hr2 ⊢
        rw [hr2]
      · unfold SelfInv
        have hid : (implicationsOf x').id = x'.id.val := rfl
        rw [← hid]; exact hself'.2
      · unfold Spec.Acc.BalanceBound at hbal ⊢
        simp only [ctxOf] at hbal ⊢
        rw [htot]; exact hbal

theorem id_taken_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (i : U64)
    (hd : MapInv u32Nat d) :
    host.accumulate.id_taken d i ⦃ b => b = (accountsOf d).contains i.val ⦄ := by
  unfold host.accumulate.id_taken
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = 2 ^ 32 - 1 := by
    rw [hi1, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax]
  split
  · rename_i hgt
    have hI : 2 ^ 32 ≤ i.val := by scalar_tac
    have := accounts_get_large d i.val hI
    rw [Std.ExtTreeMap.get?_eq_getElem?] at this
    simp [Std.ExtTreeMap.contains_eq_isSome_getElem?, this]
  · rename_i hle
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = i.val := by
      rw [hi2, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
    step with sortedMap_contains_spec _ u32Nat accountOf u32_keyRefines d i2 hd as ⟨b, hb⟩
    rw [hb]; simp [accountsOf, u32Nat, hi2v]

theorem check_id_loop_spec (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (i k : U64)
    (hd : MapInv u32Nat d) (hi : i.val < 2 ^ 32) :
    host.accumulate.check_id_loop d i k ⦃ r => r.val = JAM.checkId (accountsOf d) k.val i.val ∧ r.val < 2 ^ 32 ⦄ := by
  unfold host.accumulate.check_id_loop
  split
  · rename_i hk
    obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 := ⟨k.val - 1, by scalar_tac⟩
    rw [hk', Spec.Acc.checkId_succ]
    step with id_taken_spec d i hd as ⟨b, hb⟩
    rw [← hb]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, lift, host.accumulate.MIN_PUBLIC]
      have hs : (core.num.U64.saturating_sub i 65536#u64).val = i.val - 65536 := by
        simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
        show (BitVec.ofNat 64 (max 0 (i.val - 65536))).toNat = _
        simp only [BitVec.toNat_ofNat, Nat.zero_max]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      clear hk hbt hb
      step*
      case hmax => rw [hs]; simp [U64.max, U64.numBits]; omega
    · have hbf' : b = false := by simpa using hbt
      subst hbf'
      unfold host.accumulate.check_id_loop
      simp only [show ¬ (0#u64 > 0#u64) from by simp, ↓reduceIte, WP.spec_ok, Bool.false_eq_true]
      exact ⟨trivial, hi⟩
  · rename_i hk
    have : k.val = 0 := by scalar_tac
    simp only [this, Spec.Acc.checkId_zero, WP.spec_ok, true_and]
    omega
termination_by k.val
decreasing_by scalar_tac

@[step] theorem CASH_spec : host.general.CASH ⦃ r => r.val = JAM.Result.CASH ⦄ := by
  unfold host.general.CASH
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, Spec.Acc.CASH_eq, U64.max]

theorem mode_from_bal_spec (mode : U64) :
    host.accumulate.mode_from_bal mode ⦃ b => b = decide (mode.val = 0 ∨ mode.val = 2) ⦄ := by
  unfold host.accumulate.mode_from_bal
  split
  · rename_i h; simp [h]
  · rename_i h
    have h0 : mode.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    by_cases h2 : mode = 2#u64
    · simp [h2]
    · have : mode.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by simpa using e))
      simp [h2, h0, this]

theorem mode_to_bal_spec (mode : U64) :
    host.accumulate.mode_to_bal mode ⦃ b => b = decide (mode.val = 0 ∨ mode.val = 1) ⦄ := by
  unfold host.accumulate.mode_to_bal
  split
  · rename_i h; simp [h]
  · rename_i h
    have h0 : mode.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    by_cases h1 : mode = 1#u64
    · simp [h1]
    · have : mode.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
      simp [h1, h0, this]

theorem self_created_spec (x : ctx.Implications) (hx : ImplInv x) :
    host.accumulate.self_created x ⦃ r => r.val = (implicationsOf x).self.created ⦄ := by
  unfold host.accumulate.self_created
  step with accounts_get_spec x x.id hx as ⟨o, ho⟩
  have hs : (implicationsOf x).self = ((implicationsOf x).state.accounts.get? x.id.val).getD default := by
    rw [Spec.Acc.self_eq, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.get?_eq_getElem?]; rfl
  rw [hs, ← ho]
  cases o with
  | none => simp [Spec.Acc.default_account_eq]
  | some a => simp [accountOf]

theorem new_allowed_spec (x : ctx.Implications) (s : U32) (fb : Bool) (hx : ImplInv x) :
    host.accumulate.new_allowed x s fb ⦃ b =>
      b = (if fb then JAM.AccHost.mayModify (implicationsOf x) s.val
           else (implicationsOf x).id == JAM.effectiveSupervisor (implicationsOf x).state.accounts s.val) ⦄ := by
  unfold host.accumulate.new_allowed
  cases fb with
  | true => simp only [↓reduceIte]; exact may_modify_spec x s hx
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with Refines.JamAccount.effective_supervisor_spec x.state.accounts s hx.1.1.1 as ⟨es, hes⟩
    have hacc : (implicationsOf x).state.accounts = accountsOf x.state.accounts := rfl
    have hid : (implicationsOf x).id = x.id.val := rfl
    rw [hacc, hid, ← hes]
    by_cases h : x.id = es
    · simp [h]
    · have : x.id.val ≠ es.val := fun e => h (UScalar.eq_of_val_eq e)
      simp [h, this]

theorem new_refused_spec (x : ctx.Implications) (s : U32) (mode f : U64) (hx : ImplInv x) :
    host.accumulate.new_refused x s mode f ⦃ b =>
      b = (decide (mode.val > 3) ||
        !(if mode.val = 0 ∨ mode.val = 2 then JAM.AccHost.mayModify (implicationsOf x) s.val
          else (implicationsOf x).id == JAM.effectiveSupervisor (implicationsOf x).state.accounts s.val) ||
        (decide (f.val ≠ 0) && decide ((implicationsOf x).id ≠ (implicationsOf x).state.manager))) ⦄ := by
  unfold host.accumulate.new_refused
  split
  · rename_i h
    have : mode.val > 3 := by scalar_tac
    simp [this]
  · rename_i h
    have h3 : ¬ mode.val > 3 := by scalar_tac
    step with mode_from_bal_spec mode as ⟨b, hb⟩
    step with new_allowed_spec x s b hx as ⟨b1, hb1⟩
    have hite : (if b = true then JAM.AccHost.mayModify (implicationsOf x) s.val
        else (implicationsOf x).id == JAM.effectiveSupervisor (implicationsOf x).state.accounts s.val) =
        (if mode.val = 0 ∨ mode.val = 2 then JAM.AccHost.mayModify (implicationsOf x) s.val
        else (implicationsOf x).id == JAM.effectiveSupervisor (implicationsOf x).state.accounts s.val) := by
      rw [hb]; by_cases hm : mode.val = 0 ∨ mode.val = 2 <;> simp [hm]
    rw [hite] at hb1
    rw [← hb1]
    simp only [h3, decide_false, Bool.false_or]
    split
    · rename_i hbt
      simp only [hbt, Bool.not_true, Bool.false_or]
      split
      · rename_i hf; simp [hf]
      · rename_i hf
        have hf' : f.val ≠ 0 := fun e => hf (UScalar.eq_of_val_eq (by simpa using e))
        have hid : (implicationsOf x).id = x.id.val := rfl
        have hman : (implicationsOf x).state.manager = x.state.manager.val := rfl
        rw [hid, hman]
        by_cases hm : x.id = x.state.manager
        · simp [hm, hf']
        · have : x.id.val ≠ x.state.manager.val := fun e => hm (UScalar.eq_of_val_eq e)
          simp [hm, hf', this]
    · rename_i hbf
      have : b1 = false := by simpa using hbf
      simp [this]

/-- `new`'s payment, as jam-lean's integer arithmetic. -/
theorem new_pay_spec (sb ssb t : U64) (smin : U128) (fb : Bool) :
    host.accumulate.new_pay sb ssb smin t fb ⦃ r =>
      r.map (fun p => ((p.1.val : Int), (p.2.val : Int))) =
        (let bal : Int := if fb then (sb.val : Int) - t.val else sb.val
         let sbal : Int := if fb then ssb.val else (ssb.val : Int) - t.val
         if bal < 0 ∨ sbal < 0 ∨ bal + sbal < smin.val then none else some (bal, sbal)) ⦄ := by
  unfold host.accumulate.new_pay
  cases fb with
  | true =>
    simp only [↓reduceIte]
    split
    · rename_i h
      have : (sb.val : Int) - t.val < 0 := by have : sb.val < t.val := by scalar_tac
                                              omega
      simp [this]
    · rename_i h
      have hle : t.val ≤ sb.val := by scalar_tac
      step*
      · rename_i hlt
        have : ((sb.val : Int) - t.val) + ssb.val < smin.val := by
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac
        simp [this]
      · rename_i hge
        have : ¬ ((sb.val : Int) - t.val) + ssb.val < smin.val := by
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac
        simp only [Option.map_some, this]
        simp_all
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      have : (ssb.val : Int) - t.val < 0 := by have : ssb.val < t.val := by scalar_tac
                                               omega
      simp [this]
    · rename_i h
      have hle : t.val ≤ ssb.val := by scalar_tac
      step*
      · rename_i hlt
        have : (sb.val : Int) + ((ssb.val : Int) - t.val) < smin.val := by
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac
        simp [this]
      · rename_i hge
        have : ¬ (sb.val : Int) + ((ssb.val : Int) - t.val) < smin.val := by
          simp_all [UScalar.cast_val_eq, UScalarTy.numBits]; scalar_tac
        simp only [Option.map_some, this]
        simp_all

theorem new_reg_pick_spec (x : ctx.Implications) (i : U64) :
    host.accumulate.new_reg_pick x i ⦃ b =>
      b = decide ((implicationsOf x).id = (implicationsOf x).state.registrar ∧ i.val < 65536) ⦄ := by
  unfold host.accumulate.new_reg_pick
  have hid : (implicationsOf x).id = x.id.val := rfl
  have hreg : (implicationsOf x).state.registrar = x.state.registrar.val := rfl
  rw [hid, hreg]
  split
  · rename_i h
    simp only [host.accumulate.MIN_PUBLIC, WP.spec_ok, h, true_and]
    by_cases hi : i.val < 65536
    · have : i < 65536#u64 := by scalar_tac
      simp [this, hi]
    · have : ¬ i < 65536#u64 := by scalar_tac
      simp [this, hi]
  · rename_i h
    have : x.id.val ≠ x.state.registrar.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [this]

theorem new_full_spec (x : ctx.Implications) (i : U64) (rp : Bool) (hx : ImplInv x) :
    host.accumulate.new_full x i rp ⦃ b =>
      b = (rp && (implicationsOf x).state.accounts.contains i.val) ⦄ := by
  unfold host.accumulate.new_full
  cases rp with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    exact id_taken_spec x.state.accounts i hx.1.1.1

theorem new_ids_spec (x : ctx.Implications) (i : U64) (rp : Bool) (hx : ImplInv x)
    (hrp : rp = true → i.val < 65536) :
    host.accumulate.new_ids x i rp ⦃ r =>
      (r.1.val, r.2.val) =
        (if rp then (i.val, (implicationsOf x).nextFree)
         else ((implicationsOf x).nextFree,
           JAM.checkId (implicationsOf x).state.accounts ((implicationsOf x).state.accounts.size + 1)
             (65536 + ((implicationsOf x).nextFree - 65536 + 42) % (2 ^ 32 - 65536 - 2 ^ 8)))) ⦄ := by
  unfold host.accumulate.new_ids
  cases rp with
  | true =>
    have hi := hrp rfl
    simp only [↓reduceIte]
    step as ⟨i1, hi1⟩
    have : i1.val = i.val := by
      rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    simp [this, implicationsOf]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, host.accumulate.MIN_PUBLIC]
    have hnf := x.next_free.hBounds
    simp only [UScalarTy.numBits] at hnf
    have hs : (core.num.U64.saturating_sub (UScalar.cast .U64 x.next_free) 65536#u64).val =
        x.next_free.val - 65536 := by
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
      show (BitVec.ofNat 64 (max 0 ((UScalar.cast .U64 x.next_free).val - 65536))).toNat = _
      simp only [BitVec.toNat_ofNat, Nat.zero_max, UScalar.cast_val_eq, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega : x.next_free.val < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    have hlen := sortedMap_u32_length x.state.accounts hx.1.1.1
    step*
    case hmax => rw [hs]; simp [U64.max, U64.numBits]; omega
    have hstart : start.val = 65536 + ((implicationsOf x).nextFree - 65536 + 42) % (2 ^ 32 - 65536 - 2 ^ 8) := by
      simp only [start_post, i8_post, i7_post, i6_post, i5_post, i4_post, i3_post, hs]
      simp [Nat.shiftLeft_eq, implicationsOf, U64.size, U64.numBits]
    have hst : start.val < 2 ^ 32 := by rw [hstart]; omega
    clear start_post i8_post i7_post i6_post i5_post i4_post i3_post hs
    step with sortedMap_len_spec _ u32Nat accountOf x.state.accounts hx.1.1.1 as ⟨i9, hi9⟩
    have hsize : (implicationsOf x).state.accounts.size = i9.val := by rw [hi9]; rfl
    have hi9b : i9.val ≤ 2 ^ 32 := by
      rw [← hsize]
      have : (implicationsOf x).state.accounts.size = x.state.accounts.val.length := by
        simp only [implicationsOf, partialStateOf, accountsOf]
        rw [← Std.ExtTreeMap.length_toList, sortedMap_toList _ _ _ hx.1.1.1]; simp
      omega
    step as ⟨n, hn⟩
    unfold host.accumulate.check_id
    step with check_id_loop_spec x.state.accounts start n hx.1.1.1 hst as ⟨i11, hi11, hi11b⟩
    refine ⟨rfl, ?_⟩
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega), hi11, ← hstart, hsize]
    congr 1
    rw [hn, UScalar.cast_val_eq]
    rw [Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]

/-- `new`'s checks and update on $x$, once the 60 octets `e` are read. -/
theorem new_checked_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (x : ctx.Implications) (s i mode : U64) (e : Slice U8) (slot : U32) (hx : ImplInv x)
    (he : e.val.length = 60) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.new_checked hs x s i mode e slot ⦃ r =>
      r.1.val = (Spec.Acc.newStep (implicationsOf x) slot.val s.val i.val mode.val (sbytes e)).1 ∧
      implicationsOf r.2 = (Spec.Acc.newStep (implicationsOf x) slot.val s.val i.val mode.val (sbytes e)).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.new_checked Spec.Acc.newStep
  step with hash32_spec e (by omega) as ⟨ch, hch⟩
  have hoct : octets32 ch = (sbytes e).take 32 := by
    unfold octets32; rw [hch]; simp [sbytes, List.map_take]
  step with Refines.JamCodec.decode_le_spec e 32#usize 4#usize (by simp) (by simp; omega) as ⟨l, hl⟩
  step with Refines.JamCodec.decode_le_spec e 36#usize 8#usize (by simp) (by simp; omega) as ⟨g, hg⟩
  step with Refines.JamCodec.decode_le_spec e 44#usize 8#usize (by simp) (by simp; omega) as ⟨mg, hmg⟩
  step with Refines.JamCodec.decode_le_spec e 52#usize 8#usize (by simp) (by simp; omega) as ⟨f, hf⟩
  simp only [jam_account.REQUEST_LEN_BOUND]
  step as ⟨i0, hi0⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = JAM.ServiceAccount.requestLenBound := by
    rw [hi1, hi0]; simp [Nat.shiftLeft_eq, JAM.ServiceAccount.requestLenBound, U64.size, U64.numBits]
  rw [← hl, ← hg, ← hmg, ← hf, ← hoct]
  split
  · rename_i hge
    have : l.val ≥ JAM.ServiceAccount.requestLenBound := by rw [← hi1v]; scalar_tac
    simp only [this, ↓reduceIte]
    step*
  · rename_i hlt
    have hlb : ¬ l.val ≥ JAM.ServiceAccount.requestLenBound := by rw [← hi1v]; scalar_tac
    simp only [hlb, ↓reduceIte]
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 2 ^ 32 - 1 := by
      rw [hi2, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax]
    have hacc : (implicationsOf x).state.accounts = accountsOf x.state.accounts := rfl
    split
    · rename_i hgt
      have hS : 2 ^ 32 ≤ s.val := by scalar_tac
      rw [hacc, accounts_get_large _ _ hS]
      step*
    · rename_i hle
      step as ⟨s1, hs1⟩
      have hs1v : s1.val = s.val := by
        rw [hs1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
      rw [← hs1v]
      step with WP.spec_and (accounts_get_spec x s1 hx) (sortedMap_get_mem_u32 x.state.accounts s1 hx.1.1.1)
        as ⟨osa, hosa, hmem⟩
      rw [← hosa]
      cases osa with
      | none => step*; simp_all
      | some sa =>
        simp only [Option.map_some]
        obtain ⟨esa, hesa, hesav⟩ := hmem sa rfl
        have hAsa : AcctInv sa := hesav ▸ hx.1.1.2 esa hesa
        have hcl : jam_account.ServiceAccount.Insts.CoreCloneClone.clone sa = ok sa :=
          Refines.JamAccumulate.cloneId_account sa
        step with (show jam_account.ServiceAccount.Insts.CoreCloneClone.clone sa ⦃ r => r = sa ⦄ from by
          rw [hcl]; simp) as ⟨sa1, hsa1⟩
        subst hsa1
        step with Refines.JamAccount.min_balance_spec sa1 as ⟨smin, hsmin⟩
        step with new_refused_spec x s1 mode f hx as ⟨b, hb⟩
        rw [← hb]
        split
        · rename_i hbt
          simp only [hbt, ↓reduceIte]
          step*
        · rename_i hbf
          step with sortedMap_empty_spec _ key27 bytes as ⟨sm, hsm, hsmi⟩
          step with sortedMap_empty_spec _ octets32 bytes as ⟨sm1, hsm1, hsm1i⟩
          step with self_created_spec x hx as ⟨i3, hi3⟩
          have hl32 : l.val < 2 ^ 32 - 2 := by
            have : ¬ l.val ≥ 2 ^ 32 - 2 := hlb; omega
          step as ⟨i4, hi4⟩
          have hi4v : i4.val = l.val := by
            rw [hi4, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
          step as ⟨s2, hs2⟩
          have hs2v : s2.val = [] := by rw [hs2]; rfl
          have hsml : sm.val.length = 0 := by
            have := congrArg (fun m => m.toList.length) hsm
            simp only [sortedMap_toList _ _ _ hsmi, List.length_map] at this
            simpa using this
          step with Refines.JamAccount.request_set_spec hs hH
            { entries := sm, preimages := sm1, items := 0#u32, octets := 0#u64, gratis := f, code_hash := ch,
              balance := 0#u64, supervisor := x.id, supervisor_created := i3, supervisor_balance := 0#u64,
              min_acc_gas := g, min_memo_gas := mg, created := slot, last_acc := 0#u32, parent := x.id }
            ch i4 s2 ⟨hsmi, hsm1i⟩ (by simp only [hsml]; scalar_tac) (by simp [hs2v]; scalar_tac)
            as ⟨rs, a, hrs⟩
          have hfresh : accountOf { entries := sm, preimages := sm1, items := 0#u32, octets := 0#u64, gratis := f, code_hash := ch, balance := 0#u64, supervisor := x.id, supervisor_created := i3, supervisor_balance := 0#u64, min_acc_gas := g, min_memo_gas := mg, created := slot, last_acc := 0#u32, parent := x.id } = ({ codeHash := octets32 ch, balance := 0, supervisor := (implicationsOf x).id, supervisorCreated := (implicationsOf x).self.created, minAccGas := g.val, minMemoGas := mg.val, created := slot.val, gratis := f.val, lastAcc := 0, parent := (implicationsOf x).id } : JAM.ServiceAccount) := by
            simp only [accountOf, hsm, hsm1, hi3]; rfl
          rcases hrs with ⟨_, ha, hAa⟩ | ⟨_, _, hbad⟩
          swap
          · exfalso
            rw [hfresh, Spec.Account.requestSet_eq, Spec.Account.requestGet_eq] at hbad
            simp [Std.ExtTreeMap.get?_eq_getElem?] at hbad
            omega
          rw [hfresh, hi4v, hs2v] at ha
          simp only [slotsOf, List.map_nil] at ha
          generalize hA0 : JAM.ServiceAccount.requestSet ({ codeHash := octets32 ch, balance := 0, supervisor := (implicationsOf x).id, supervisorCreated := (implicationsOf x).self.created, minAccGas := g.val, minMemoGas := mg.val, created := slot.val, gratis := f.val, lastAcc := 0, parent := (implicationsOf x).id } : JAM.ServiceAccount) (octets32 ch) l.val [] = A0 at ha ⊢
          have hA0f : A0.balance = 0 ∧ A0.supervisorBalance = 0 ∧ A0.items = 2 ∧ A0.octets = 81 + l.val ∧ A0.gratis = f.val := by
            rw [← hA0, Spec.Account.requestSet_eq, Spec.Account.requestGet_eq]
            simp [Std.ExtTreeMap.get?_eq_getElem?, hl32]
          step with Refines.JamAccount.min_balance_spec a as ⟨tt, htt⟩
          rw [ha] at htt
          have httb : tt.val < 2 ^ 64 := by
            rw [htt, Spec.Account.minBalance_eq, hA0f.2.2.1, hA0f.2.2.2.1]; omega
          step as ⟨t1, ht1⟩
          have ht1v : t1.val = A0.minBalance := by
            rw [ht1, UScalar.cast_val_eq, ← htt]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
          have hab : a.balance.val = 0 ∧ a.supervisor_balance.val = 0 := by
            have h1 := congrArg JAM.ServiceAccount.balance ha
            have h2 := congrArg JAM.ServiceAccount.supervisorBalance ha
            simp only [accountOf] at h1 h2
            exact ⟨h1.trans hA0f.1, h2.trans hA0f.2.1⟩
          step with mode_to_bal_spec mode as ⟨b1, hb1⟩
          step with (show (if b1 = true then ok (t1, a.supervisor_balance) else ok (a.balance, t1) : Result (U64 × U64)) ⦃ p =>
              p.1.val = (if mode.val = 0 ∨ mode.val = 1 then A0.minBalance else 0) ∧
              p.2.val = A0.minBalance - (if mode.val = 0 ∨ mode.val = 1 then A0.minBalance else 0) ⦄ from by
            rw [hb1]
            by_cases hm : mode.val = 0 ∨ mode.val = 1
            · simp [hm, ht1v, hab.2]
            · simp [hm, ht1v, hab.1]) as ⟨i5, i6, hi5, hi6⟩
          step with mode_from_bal_spec mode as ⟨b2, hb2⟩
          step with new_pay_spec sa1.balance sa1.supervisor_balance t1 smin b2 as ⟨o1, ho1⟩
          rw [hb2, ht1v, hsmin] at ho1
          simp only [decide_eq_true_eq] at ho1
          have hsa : (accountOf sa1).balance = sa1.balance.val ∧ (accountOf sa1).supervisorBalance = sa1.supervisor_balance.val := ⟨rfl, rfl⟩
          rw [hsa.1, hsa.2]
          have hmode : ∀ (P : Prop) [Decidable P], ((if P then (1 : Int) else 0) = 1 ∨ (if P then (1 : Int) else 0) = 0) := by
            intro P _; split <;> simp
          clear hmode
          by_cases hm : mode.val = 0 ∨ mode.val = 2 <;> simp only [hm, ↓reduceIte] at ho1 ⊢
          all_goals
            cases o1 with
            | none =>
              simp only [Option.map_none] at ho1
              split at ho1
              · rename_i hcash
                rw [if_pos hcash]
                step*
              · simp at ho1
            | some p =>
              obtain ⟨bal, sbal⟩ := p
              simp only [Option.map_some] at ho1
              split at ho1
              · simp at ho1
              · rename_i hnc
                rw [if_neg hnc]
                simp only [Option.some.injEq, Prod.mk.injEq] at ho1
                obtain ⟨hbal, hsbal⟩ := ho1
                dsimp only
                step with new_reg_pick_spec x i as ⟨rp, hrp⟩
                step with new_full_spec x i rp hx as ⟨b3, hb3⟩
                have hfull : ((implicationsOf x).id = (implicationsOf x).state.registrar ∧ i.val < 65536 ∧
                    (implicationsOf x).state.accounts.contains i.val) ↔ b3 = true := by
                  rw [hb3, hrp]; simp [and_assoc]
                split
                · rename_i hb3t
                  rw [if_pos (hfull.mpr hb3t)]
                  step*
                · rename_i hb3f
                  rw [if_neg (fun h => hb3f (hfull.mp h))]
                  step with new_ids_spec x i rp hx (fun h => by rw [hrp] at h; simp at h; exact h.2)
                    as ⟨nid, next, hids⟩
                  have hcap1 : x.state.accounts.val.length < Usize.max :=
                    Nat.lt_of_le_of_lt (sortedMap_u32_length _ hx.1.1.1) h64
                  step with WP.spec_and
                    (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines x.state.accounts nid
                      { a with balance := i5, supervisor_balance := i6 } hx.1.1.1 hcap1)
                    (sortedMap_insert_spec _ u32Nat _root_.id u32_keyRefines x.state.accounts nid
                      { a with balance := i5, supervisor_balance := i6 } hx.1.1.1 hcap1)
                    as ⟨sm2, hsm2, hsm2i, hsm2', _⟩
                  have hcap2 : sm2.val.length < Usize.max := Nat.lt_of_le_of_lt (sortedMap_u32_length _ hsm2i) h64
                  step with WP.spec_and
                    (sortedMap_insert_spec _ u32Nat accountOf u32_keyRefines sm2 s1
                      { sa1 with balance := bal, supervisor_balance := sbal } hsm2i hcap2)
                    (sortedMap_insert_spec _ u32Nat _root_.id u32_keyRefines sm2 s1
                      { sa1 with balance := bal, supervisor_balance := sbal } hsm2i hcap2)
                    as ⟨sm3, hsm3, hsm3i, hsm3', _⟩
                  step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified s1 hx.2.2 (modified_cap x hx h64)
                    as ⟨ss, hss, hssi⟩
                  step as ⟨i7, hi7⟩
                  have hids' : (nid.val, next.val) =
                      (if (implicationsOf x).id = (implicationsOf x).state.registrar ∧ i.val < 65536 then
                        (i.val, (implicationsOf x).nextFree)
                      else ((implicationsOf x).nextFree,
                        JAM.checkId (implicationsOf x).state.accounts ((implicationsOf x).state.accounts.size + 1)
                          (65536 + ((implicationsOf x).nextFree - 65536 + 42) % (2 ^ 32 - 65536 - 2 ^ 8)))) := by
                    rw [hids, hrp]; by_cases hc : (implicationsOf x).id = (implicationsOf x).state.registrar ∧ i.val < 65536 <;> simp [hc]
                  have hsub2 := accounts_insert_sub _ _ hx.1.1.1 hsm2i _ _ hsm2'
                  have hsub3 := accounts_insert_sub _ _ hsm2i hsm3i _ _ hsm3'
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hi7, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := nid.hBounds; simp_all [UScalarTy.numBits]; omega)]
                    rw [← hids']
                  · rw [← hids', Spec.Acc.putAcct_eq]
                    simp only [← hbal, ← hsbal, Int.toNat_natCast]
                    have hna : accountOf { a with balance := i5, supervisor_balance := i6 } =
                        { A0 with balance := (if mode.val = 0 ∨ mode.val = 1 then A0.minBalance else 0),
                                  supervisorBalance := A0.minBalance - (if mode.val = 0 ∨ mode.val = 1 then A0.minBalance else 0) } := by
                      have h0 : accountOf { a with balance := i5, supervisor_balance := i6 } =
                          { accountOf a with balance := i5.val, supervisorBalance := i6.val } := rfl
                      rw [h0, ha, hi5, hi6]
                    have hsa' : accountOf { sa1 with balance := bal, supervisor_balance := sbal } =
                        { accountOf sa1 with balance := bal.val, supervisorBalance := sbal.val } := rfl
                    simp only [implicationsOf, partialStateOf, accountsOf, hsm3, hsm2, hss, u32Nat, hna, hsa']
                    try rfl
                  · refine ⟨⟨⟨hsm3i, ?_⟩, hx.1.2⟩, hx.2.1, hssi⟩
                    intro e he
                    rcases hsub3 e he with ⟨e', he', hv⟩ | hv
                    · rcases hsub2 e' he' with ⟨e'', he'', hv'⟩ | hv'
                      · rw [← hv, ← hv']; exact hx.1.1.2 e'' he''
                      · rw [← hv, hv']; exact hAa
                    · rw [hv]; exact hAsa

/-- `new` (Ω_N) on the context, at the timeslot `slot`. -/
theorem host_new_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (env : JAM.AccEnv) (henv : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_new hs inst gas regs m slot c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.new env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_new
  step as ⟨i, hi⟩
  step as ⟨mode, hmode⟩
  step as ⟨o, ho⟩
  step with charge_spec gas (some 3855#u64) 3855 (by simp [GasIs]) as ⟨cg, hcg⟩
  rw [Spec.Acc.new_eq, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    rw [reg10, ← ho]
    step with read_mem_spec inst R hok m μ hR o 60#u64 h64 as ⟨oe, hoe⟩
    rw [Spec.Acc.readMem_eq] at hoe
    rw [Spec.Acc.accReadMem_eq]
    cases oe with
    | none =>
      simp only [Option.map_none] at hoe
      split at hoe
      · simp at hoe
      · rename_i hnr
        simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some ev =>
      simp only [Option.map_some] at hoe
      split at hoe
      · rename_i hrd
        simp only [Option.some.injEq] at hoe
        simp only [hrd, ↓reduceIte]
        step as ⟨w, hw⟩
        step with tgt_spec w c.x.id as ⟨ss, hss⟩
        rw [reg7, reg8, reg9, ← hw, ← hi, ← hmode, henv]
        have hid : (ctxOf c).1.id = c.x.id.val := rfl
        rw [hid, ← hss]
        have hel : (alloc.vec.Vec.deref ev).val.length = 60 := by
          have hl := congrArg List.length hoe
          simp only [bytes, List.length_map, Spec.Pvm.length_readN] at hl
          simp [alloc.vec.Vec.deref]; omega
        step with new_checked_spec hs hH c.x ss i mode (alloc.vec.Vec.deref ev) slot hc.1 hel h64
          as ⟨r1, x', hr1, hr2, hr3⟩
        rw [Refines.JamAccount.sbytes_deref, hoe] at hr1 hr2
        step as ⟨regs1, hregs1⟩
        simp only [AgreesAcc, hostStatusOf, true_and]
        refine ⟨⟨by rw [hregs1, regsOf_set7, hr1]; rfl, hR, ?_⟩, ⟨hr3, hc.2⟩⟩
        simp only [ctxOf] at hr2 ⊢
        rw [hr2]
      · simp at hoe

/-- From the bridged context agreeing with jam-lean's, `KeepsX` gives `SelfInv` and `BalanceBound`. -/
theorem keeps_of_agree (c c' : ctx.AccCtx) (X' : JAM.Implications) (h : ctxOf c' = (X', (ctxOf c).2) ∨ (ctxOf c').1 = X')
    (hk : Spec.Acc.KeepsX (ctxOf c).1 X') (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts) :
    SelfInv c'.x ∧ Spec.Acc.BalanceBound (ctxOf c').1.state.accounts := by
  have h1 : implicationsOf c'.x = X' := by
    rcases h with h | h
    · exact congrArg Prod.fst h
    · exact h
  obtain ⟨hid, hs, ht⟩ := hk
  refine ⟨?_, ?_⟩
  · unfold SelfInv
    have : (implicationsOf c'.x).id = c'.x.id.val := rfl
    rw [← this, h1]; exact hs
  · unfold Spec.Acc.BalanceBound at hbal ⊢
    show Spec.Acc.total (implicationsOf c'.x).state.accounts < 2 ^ 64
    rw [h1]; exact Nat.lt_of_le_of_lt ht hbal

/-- `upgrade` returns `SelfInv` and `BalanceBound`. -/
theorem host_upgrade_keeps {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (c : ctx.AccCtx) (hc : CtxInv c) (hself : SelfInv c.x)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_upgrade inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.upgrade gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_upgrade_spec inst R hok gas regs m μ hR c hc h64)
  rintro r ⟨hA, hC⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.upgrade_keeps gas.val (regsOf regs) μ (ctxOf c) hself

/-- `new` returns `SelfInv` and `BalanceBound`. -/
theorem host_new_keeps {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (env : JAM.AccEnv) (henv : env.slot = slot.val) (c : ctx.AccCtx) (hc : CtxInv c) (hself : SelfInv c.x)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_new hs inst gas regs m slot c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.new env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ∧
      SelfInv r.2.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_new_spec hs hH inst R hok gas regs m μ hR slot env henv c hc h64)
  rintro r ⟨hA, hC⟩
  refine ⟨hA, hC, keeps_of_agree c r.2.2.2 _ (Or.inr (congrArg Prod.fst hA.2.2.2.2)) ?_ hbal⟩
  exact Spec.Acc.new_keeps env gas.val (regsOf regs) μ (ctxOf c) hself

/-- `supervisor` returns `SelfInv` and `BalanceBound`. -/
theorem host_supervisor_keeps (gas : U64) (regs : Std.Array U64 13#usize) (μ : PVM.Memory)
    (c : ctx.AccCtx) (hc : CtxInv c) (hself : SelfInv c.x)
    (hbal : Spec.Acc.BalanceBound (ctxOf c).1.state.accounts) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_supervisor gas regs c ⦃ r =>
      ctxOf r.2.2 = (JAM.AccHost.supervisor gas.val (regsOf regs) μ (ctxOf c)).ctx ∧ CtxInv r.2.2 ∧
      SelfInv r.2.2.x ∧ Spec.Acc.BalanceBound (ctxOf r.2.2).1.state.accounts ⦄ := by
  apply WP.spec_mono (host_supervisor_spec gas regs μ c hc h64)
  rintro r ⟨_, _, _, _, hctx, hC⟩
  refine ⟨hctx, hC, keeps_of_agree c r.2.2 _ (Or.inr (congrArg Prod.fst hctx)) ?_ hbal⟩
  exact Spec.Acc.supervisor_keeps gas.val (regsOf regs) μ (ctxOf c) hself

/-- `host_new_spec` at the model hash on the page memory: its parameter hypotheses are satisfiable. -/
theorem host_new_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (slot : U32) (env : JAM.AccEnv) (henv : env.slot = slot.val)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_new Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m slot c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.new env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_new_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR slot env henv c hc h64


/-- `host_new_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_new_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (slot : U32) (env : JAM.AccEnv) (henv : env.slot = slot.val)
    (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_new jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256 jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m slot c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.new env gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_new_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR slot env henv c hc h64
/-- `henv` only names the environment: every environment with that slot meets it. -/
theorem host_new_env {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (slot : U32)
    (e : JAM.AccEnv) (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_new hs inst gas regs m slot c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.new { e with slot := slot.val } gas.val (regsOf regs) μ (ctxOf c)) ∧
        CtxInv r.2.2.2 ⦄ :=
  host_new_spec hs hH inst R hok gas regs m μ hR slot _ rfl c hc h64

end Refines.JamAccumulate
