import Refines.JamAccumulate.General
import Refines.JamAccumulate.Ctx
import Bridge.JamAccumulate
import Spec.JamAccumulate.Accumulate

/-! # The accumulate host functions `write`, `checkpoint`, `yield` refine jam-lean's

Each host function of `crates/jam-accumulate/src/host/accumulate.rs` takes the accumulation context
`(x, y)` (`ctx.AccCtx`, read through `Bridge.Acc.ctxOf`). Each theorem holds for every memory
instance meeting `MemOK`, and returns the context invariant `CtxInv`. The proofs use jam-lean only
through `Spec/JamAccumulate/*.lean` and `Spec/JamAccount.lean`. -/

open Aeneas Aeneas.Std Result

namespace Refines.JamAccumulate

open jam_accumulate Bridge Bridge.Pvm Bridge.Acc Bridge.JamCollections Refines.JamCollections Bridge.Account

/-- A Rust accumulate host-call result agrees with jam-lean's `HostOut AccCtx`: exit reason, gas,
    registers, memory (through `R`) and context (through `ctxOf`). -/
def AgreesAcc {M : Type} (R : M → PVM.Memory → Prop)
    (r : (jam_pvm.psi_h.HostStatus × U64) × Std.Array U64 13#usize × M × ctx.AccCtx)
    (o : JAM.HostOut JAM.AccCtx) : Prop :=
  hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ regsOf r.2.1 = o.regs ∧ R r.2.2.1 o.mem ∧
    ctxOf r.2.2.2 = o.ctx

/-- $\Omega_C$, `checkpoint`. It touches no memory: jam-lean's memory is returned unchanged. -/
theorem host_checkpoint_spec (gas : U64) (regs : Std.Array U64 13#usize) (μ : PVM.Memory)
    (c : ctx.AccCtx) (hc : CtxInv c) :
    host.accumulate.host_checkpoint gas regs c ⦃ r =>
      let o := JAM.AccHost.checkpoint gas.val (regsOf regs) μ (ctxOf c)
      hostStatusOf r.1.1 = o.status ∧ r.1.2.val = o.gas ∧ regsOf r.2.1 = o.regs ∧ o.mem = μ ∧
        ctxOf r.2.2 = o.ctx ∧ CtxInv r.2.2 ⦄ := by
  unfold host.accumulate.host_checkpoint
  step with charge_spec gas (some 103#u64) 103 (by simp [GasIs]) as ⟨g, hg⟩
  rw [Spec.Acc.checkpoint_eq, charged_of_charge hg]
  cases g with
  | none => simp [hostStatusOf, hc]
  | some left =>
    dsimp only
    have hcl := cloneId_implications c.x
    simp only [ctx.Implications.Insts.CoreCloneClone] at hcl
    rw [hcl]
    simp only [bind_tc_ok]
    step as ⟨regs1, hregs1⟩
    simp only [WP.spec_ok, hostStatusOf, true_and]
    refine ⟨by rw [hregs1, regsOf_set7], ?_, ⟨hc.1, hc.1⟩⟩
    simp [ctxOf]

/-- `yield`'s copy of the 32 hash octets. -/
@[step] theorem host_yield_loop_spec (hv : alloc.vec.Vec U8) (h : Std.Array U8 32#usize) (i : Usize)
    (hl : hv.val.length = 32) (hi : i.val ≤ 32) :
    host.accumulate.host_yield_loop hv h i ⦃ r => r.val = h.val.take i.val ++ hv.val.drop i.val ⦄ := by
  unfold host.accumulate.host_yield_loop
  split
  · step*
    rw [r_post, i2_post, a_post]
    apply List.ext_getElem
    · simp [hl]; omega
    · intro j h1 h2
      simp only [Std.Array.set_val_eq, List.getElem_append, List.length_take, List.length_set,
        List.getElem_take, List.getElem_set, List.getElem_drop, i1_post]
      simp at h1 h2 ⊢
      split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
  · have : i.val = 32 := by scalar_tac
    simp [this, hl]
termination_by 32 - i.val
decreasing_by scalar_tac

/-- $\Omega_{\text{♉}}$, `yield`. -/
theorem host_yield_spec {M : Type} (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop)
    (hok : MemOK inst R) (gas : U64) (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory)
    (hR : R m μ) (c : ctx.AccCtx) (hc : CtxInv c) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_yield inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.yield gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_yield
  step with charge_spec gas (some 98#u64) 98 (by simp [GasIs]) as ⟨g, hg⟩
  rw [Spec.Acc.yield_eq, charged_of_charge hg]
  cases g with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    step as ⟨o, ho⟩
    rw [reg7, ← ho]
    step with read_mem_spec inst R hok m μ hR o 32#u64 h64 as ⟨o1, ho1⟩
    rw [Spec.Acc.readMem_eq] at ho1
    rw [Spec.Acc.accReadMem_eq]
    cases o1 with
    | none =>
      simp only [Option.map_none] at ho1
      split at ho1
      · simp at ho1
      · rename_i hnr
        simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some hv =>
      simp only [Option.map_some] at ho1
      split at ho1
      · rename_i hrd
        simp only [Option.some.injEq] at ho1
        have hl : hv.val.length = 32 := by
          have := congrArg List.length ho1
          simpa [bytes, Spec.Pvm.length_readN] using this
        step as ⟨h1, hh1⟩
        have hk : octets32 h1 = μ.readN o.val 32 := by
          rw [← ho1]; simp [octets32, bytes, hh1]
        step as ⟨regs1, hregs1⟩
        simp only [hrd, ↓reduceIte, Spec.Acc.r7_eq, Spec.Acc.updX_eq, WP.spec_ok, AgreesAcc,
          hostStatusOf, true_and]
        refine ⟨⟨by rw [hregs1, regsOf_set7]; simp [Spec.Acc.OK_eq, host.general.OK], hR, ?_⟩, ?_⟩
        · simp [ctxOf, implicationsOf, hk]
        · exact ⟨⟨hc.1.1, hc.1.2.1, hc.1.2.2⟩, hc.2⟩
      · simp at ho1

theorem tgt_spec (w : U64) (s : U32) :
    host.accumulate.tgt w s ⦃ r => r.val = JAM.AccHost.tgt w.val s.val ⦄ := by
  unfold host.accumulate.tgt
  rw [Spec.Acc.tgt_eq]
  split
  · rename_i h
    have : w.val = 2 ^ 64 - 1 := by rw [h]; simp [core.num.U64.MAX, U64.rMax, U64.numBits]
    simp [this, UScalar.cast_val_eq]
    have := s.hBounds; simp [UScalarTy.numBits] at this ⊢; omega
  · rename_i h
    have hne : w.val ≠ 2 ^ 64 - 1 := fun e => h (by
      apply UScalar.eq_of_val_eq; rw [e]; simp [core.num.U64.MAX, U64.rMax, U64.numBits])
    simp only [WP.spec_ok]
    rw [if_neg hne]

theorem may_modify_spec (x : ctx.Implications) (d : U32) (hx : ImplInv x) :
    host.accumulate.may_modify x d ⦃ b => b = JAM.AccHost.mayModify (implicationsOf x) d.val ⦄ := by
  unfold host.accumulate.may_modify
  rw [Spec.Acc.mayModify_eq]
  split
  · rename_i h
    simp [implicationsOf, h]
  · rename_i h
    have h' : x.id.val ≠ d.val := fun e => h (UScalar.eq_of_val_eq e)
    step with Refines.JamAccount.effective_supervisor_spec x.state.accounts d hx.1.1.1 as ⟨e, he⟩
    simp only [implicationsOf, partialStateOf]
    rw [← he]
    have hd : (x.id.val == d.val) = false := by simpa using h'
    rw [hd, Bool.false_or]
    by_cases he' : x.id = e
    · simp [he']
    · have : x.id.val ≠ e.val := fun q => he' (UScalar.eq_of_val_eq q)
      simp [he', this]

@[step] theorem WHO_spec : host.general.WHO ⦃ r => r.val = JAM.Result.WHO ⦄ := by
  unfold host.general.WHO
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, Spec.Acc.WHO_eq, U64.max]
@[step] theorem HUH_spec : host.general.HUH ⦃ r => r.val = JAM.Result.HUH ⦄ := by
  unfold host.general.HUH
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, Spec.Acc.HUH_eq, U64.max]
@[step] theorem FULL_spec : host.general.FULL ⦃ r => r.val = JAM.Result.FULL ⦄ := by
  unfold host.general.FULL
  step* <;> simp_all [core.num.U64.MAX, U64.rMax, U64.numBits, Spec.Acc.FULL_eq, U64.max]

/-- `storageWrite` changes only the storage and the footprint. -/
theorem storageWrite_fields (a : JAM.ServiceAccount) (k v : List UInt8) :
    (a.storageWrite k v).balance = a.balance ∧ (a.storageWrite k v).supervisorBalance = a.supervisorBalance ∧
      (a.storageWrite k v).gratis = a.gratis := by
  rw [Spec.Account.storageWrite_eq]; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The capacity bound `hcap` on implications: each account's storage dictionary and the modified
    set can grow by one entry (physical capacity, as jam-collections' `hcap`). -/
def XCap (x : ctx.Implications) : Prop :=
  (∀ e ∈ x.state.accounts.val, e.value.entries.val.length < Usize.max) ∧
    x.modified.val.length < Usize.max

theorem write_checked_spec {Hs : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (x : ctx.Implications) (d : U32) (k v : Slice U8) (hx : ImplInv x) (hcap : XCap x)
    (hk : k.val.length + 4 ≤ Usize.max) :
    host.accumulate.write_checked hs x d k v ⦃ r =>
      r.1.val = (Spec.Acc.writeStep (implicationsOf x) d.val (sbytes k) (sbytes v)).1 ∧
      implicationsOf r.2 = (Spec.Acc.writeStep (implicationsOf x) d.val (sbytes k) (sbytes v)).2 ∧
      ImplInv r.2 ⦄ := by
  unfold host.accumulate.write_checked Spec.Acc.writeStep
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
    step with Refines.JamAccount.storage_write_counts_spec hs hH a k v hA hk as ⟨key, counts, hkey, hc⟩
    have hw := Refines.JamAccount.writeRes_eq a (sbytes k) (sbytes v)
    simp only [Refines.JamAccount.length_sbytes] at hw
    rw [hw] at hc
    step with sortedMap_get_spec _ key27 bytes Refines.JamAccount.key27_keyRefines a.entries key hA.1
      as ⟨o1, ho1⟩
    have hsg : (accountOf a).storageGet (sbytes k) = o1.map bytes := by
      rw [Spec.Account.storageGet_eq, ho1, ← hkey, Std.ExtTreeMap.get?_eq_getElem?]; rfl
    step with (show (match o1 with
        | none => ok host.general.NONE
        | some o2 => ok (UScalar.cast .U64 (alloc.vec.Vec.len o2))) ⦃ old =>
          old.val = (match (accountOf a).storageGet (sbytes k) with
            | some old => old.length
            | none => JAM.Result.NONE) ⦄ from by
      rw [hsg]
      cases o1 with
      | none => simp [NONE_val]
      | some o2 =>
        simp only [WP.spec_ok, Option.map_some, UScalar.cast_val_eq, alloc.vec.Vec.len, bytes,
          List.length_map]
        exact Nat.mod_eq_of_lt (by have := Bridge.Pvm.usize_max_lt; simp [UScalarTy.numBits]; scalar_tac))
      as ⟨old, hold⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨funds, hfunds⟩
    have hfv : funds.val = (accountOf a).balance + (accountOf a).supervisorBalance := by
      rw [hfunds, hi, hi1]; simp [UScalar.cast_val_eq, accountOf, UScalarTy.numBits]
      have := a.balance.hBounds; have := a.supervisor_balance.hBounds
      rw [Nat.mod_eq_of_lt (by simp_all [UScalarTy.numBits]; omega),
        Nat.mod_eq_of_lt (by simp_all [UScalarTy.numBits]; omega)]
    step with may_modify_spec x d hx as ⟨b, hb⟩
    rw [← hb]
    have hsw := storageWrite_fields (accountOf a) (sbytes k) (sbytes v)
    split
    · rename_i hbt
      simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases counts with
      | none =>
        have hof : JAM.AccHost.overFull ((accountOf a).storageWrite (sbytes k) (sbytes v)) = true := by
          rw [Spec.Acc.overFull_eq]; simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases hc with h | h <;> omega
        simp only [hof, ↓reduceIte]
        step*
      | some c =>
        obtain ⟨items, octets⟩ := c
        obtain ⟨hiv, hov⟩ := hc
        dsimp only
        step with Refines.JamAccount.threshold_spec items octets a.gratis as ⟨t, ht⟩
        have hmin : ((accountOf a).storageWrite (sbytes k) (sbytes v)).minBalance = t.val := by
          rw [Spec.Account.minBalance_eq, ht, hsw.2.2]
          simp only at hiv hov
          rw [← hiv, ← hov]; simp [accountOf]
        have hof : JAM.AccHost.overFull ((accountOf a).storageWrite (sbytes k) (sbytes v)) =
            decide (t.val > funds.val) := by
          simp only at hiv hov
          have hit : ¬ ((accountOf a).storageWrite (sbytes k) (sbytes v)).items ≥ 2 ^ 32 := by
            rw [← hiv]; have := items.hBounds; simp [UScalarTy.numBits] at this; omega
          have hot : ¬ ((accountOf a).storageWrite (sbytes k) (sbytes v)).octets ≥ 2 ^ 64 := by
            rw [← hov]; have := octets.hBounds; simp [UScalarTy.numBits] at this; omega
          rw [Spec.Acc.overFull_eq, hmin, hsw.1, hsw.2.1, ← hfv]
          simp only [hit, hot, decide_false, Bool.or_false]
        split
        · rename_i hgt
          have : t.val > funds.val := hgt
          simp only [hof, this, decide_true, ↓reduceIte]
          step*
        · rename_i hle
          have : ¬ t.val > funds.val := hle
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
            step with Refines.JamAccount.storage_commit_spec a1 key v items octets hA hcapa as ⟨a2, ha2, hA2⟩
            step with sortedSet_insert_spec _ u32Nat u32_keyRefines x.modified d hx.2.2 hcap.2 as ⟨ss, hss, hssi⟩
            have hsw2 : accountOf a2 = (accountOf a1).storageWrite (sbytes k) (sbytes v) := by
              simp only at hiv hov
              rw [ha2, hiv, hov, Spec.Account.storageWrite_eq, ← hkey]
              by_cases hv : v.val.length = 0
              · simp [hv]
              · simp [hv]
            obtain ⟨hmap, hminv, hmem2⟩ := hg3 a2 rfl
            refine ⟨hold, ?_, ?_⟩
            · rw [Spec.Acc.putAcct_eq]
              simp only [implicationsOf, partialStateOf, accountsOf, hss, hmap, hsw2]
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

/-- No account has an id of $2^{32}$ or more. -/
theorem accounts_get_large (d : jam_collections.SortedMap U32 jam_account.ServiceAccount) (D : Nat)
    (hD : 2 ^ 32 ≤ D) : (accountsOf d).get? D = none := by
  simp only [accountsOf, sortedMap, Std.ExtTreeMap.get?_eq_getElem?]
  apply Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false
  simp only [List.map_map, List.contains_eq_any_beq, List.any_eq_false, List.mem_map,
    Function.comp_apply, beq_iff_eq]
  rintro x ⟨e, _, rfl⟩
  simp only [entry, u32Nat]
  intro hx
  have := e.key.hBounds
  simp [UScalarTy.numBits] at this
  omega

/-- $\Omega_W$, `write`. -/
theorem host_write_spec {Hs M : Type} (hs : jam_hash.Blake2b256 Hs) (hH : HashRefines hs.hash256)
    (inst : jam_pvm.mem.Mem M) (R : M → PVM.Memory → Prop) (hok : MemOK inst R) (gas : U64)
    (regs : Std.Array U64 13#usize) (m : M) (μ : PVM.Memory) (hR : R m μ) (c : ctx.AccCtx)
    (hc : CtxInv c) (hcap : XCap c.x) (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_write hs inst gas regs m c ⦃ r =>
      AgreesAcc R r (JAM.AccHost.write gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ := by
  unfold host.accumulate.host_write
  step as ⟨ko, hko⟩
  step as ⟨kz, hkz⟩
  step as ⟨vo, hvo⟩
  step as ⟨vz, hvz⟩
  step with mem_gas_spec 3358#u64 kz (by simp) as ⟨i, hi⟩
  step with add_gas_spec 2442#u64 i _ hi as ⟨o, ho⟩
  step with (show (match o with
      | none => ok none
      | some g1 => do
        let o2 ← host.general.mem_gas 216#u64 vz
        host.general.add_gas g1 o2) ⦃ g => GasIs g (2442 + JAM.memGas 3358 kz.val +
          JAM.memGas 216 vz.val) ⦄ from by
      cases o with
      | none => simp only [GasIs] at ho ⊢; simp only [WP.spec_ok]; simp at ho; omega
      | some g1 =>
        simp only [GasIs] at ho
        dsimp only
        step with mem_gas_spec 216#u64 vz (by simp) as ⟨i2, hi2⟩
        step with add_gas_spec g1 i2 _ hi2 as ⟨g, hg⟩
        rw [← ho]; exact hg) as ⟨g, hg⟩
  step with charge_spec gas g _ hg as ⟨cg, hcg⟩
  obtain ⟨hW1, hW2, hW3⟩ := Spec.Acc.write_consts
  rw [Spec.Acc.write_eq, hW1, hW2, hW3, reg9, reg11, ← hkz, ← hvz, charged_of_charge hcg]
  cases cg with
  | none => simp [AgreesAcc, hostStatusOf, hR, hc]
  | some left =>
    dsimp only
    rw [reg8, reg10, ← hko, ← hvo]
    step with read_mem_spec inst R hok m μ hR ko kz h64 as ⟨ok1, hok1⟩
    rw [Spec.Acc.readMem_eq] at hok1
    cases ok1 with
    | none =>
      simp only [Option.map_none] at hok1
      split at hok1
      · simp at hok1
      · rename_i hnr
        simp [hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
    | some kk =>
      simp only [Option.map_some] at hok1
      split at hok1
      · rename_i hrk
        simp only [Option.some.injEq] at hok1
        step with read_mem_spec inst R hok m μ hR vo vz h64 as ⟨ov1, hov1⟩
        rw [Spec.Acc.readMem_eq] at hov1
        cases ov1 with
        | none =>
          simp only [Option.map_none] at hov1
          split at hov1
          · simp at hov1
          · rename_i hnr
            simp [hrk, hnr, Spec.Acc.panic_eq, AgreesAcc, hostStatusOf, hR, hc]
        | some vv =>
          simp only [Option.map_some] at hov1
          split at hov1
          · rename_i hrv
            simp only [Option.some.injEq] at hov1
            simp only [hrk, hrv, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            step as ⟨w, hw⟩
            step with tgt_spec w c.x.id as ⟨dd, hdd⟩
            rw [reg7, ← hw]
            have hid : (ctxOf c).1.id = c.x.id.val := rfl
            rw [hid, ← hdd]
            step as ⟨i1, hi1⟩
            have hi1v : i1.val = 2 ^ 32 - 1 := by
              rw [hi1, UScalar.cast_val_eq]; simp [core.num.U32.MAX, U32.rMax, U32.numBits]
            split
            · rename_i hgt
              have hD : 2 ^ 32 ≤ dd.val := by scalar_tac
              have hws : Spec.Acc.writeStep (ctxOf c).1 dd.val (μ.readN ko.val kz.val) (μ.readN vo.val vz.val) =
                  (JAM.Result.WHO, (ctxOf c).1) := by
                unfold Spec.Acc.writeStep
                rw [show (ctxOf c).1.state.accounts = accountsOf c.x.state.accounts from rfl,
                  accounts_get_large _ _ hD]
              rw [hws]
              step*
              simp only [AgreesAcc, hostStatusOf, true_and]
              refine ⟨⟨by simp_all [regsOf_set7], hR, trivial⟩, hc⟩
            · rename_i hle
              have hD : dd.val < 2 ^ 32 := by scalar_tac
              step as ⟨d1, hd1⟩
              have hd1v : d1.val = dd.val := by
                rw [hd1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
              have hkl : (alloc.vec.Vec.deref kk).val.length + 4 ≤ Usize.max := by
                have hl := congrArg List.length hok1
                simp only [bytes, List.length_map, Spec.Pvm.length_readN] at hl
                have := len_le_of_readable μ _ _ hrk
                rw [usize_max_of_h64 h64]; simp [alloc.vec.Vec.deref]; omega
              step with write_checked_spec hs hH c.x d1 (alloc.vec.Vec.deref kk) (alloc.vec.Vec.deref vv)
                hc.1 hcap hkl as ⟨r, x', hr1, hr2, hr3⟩
              rw [Refines.JamAccount.sbytes_deref, Refines.JamAccount.sbytes_deref, hok1, hov1, hd1v] at hr1 hr2
              step as ⟨regs1, hregs1⟩
              simp only [WP.spec_ok, AgreesAcc, hostStatusOf, true_and]
              refine ⟨⟨by rw [hregs1, regsOf_set7, hr1]; rfl, hR, ?_⟩, ⟨hr3, hc.2⟩⟩
              simp only [ctxOf] at hr2 ⊢
              rw [hr2]
          · simp at hov1
      · simp at hok1

/-- `host_write_spec` at the model hash on the page memory: its parameter hypotheses (`HashRefines`,
    `MemOK`) are satisfiable. The capacity bound `XCap` holds for any state small enough to exist. -/
theorem host_write_model (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (c : ctx.AccCtx) (hc : CtxInv c) (hcap : XCap c.x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_write Refines.JamAccount.modelHasher jam_pvm.memory.Memory.Insts.Jam_pvmMemMem
      gas regs m c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.write gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_write_spec _ hashRefines_model _ memRel Refines.JamPvm.memory_memOK gas regs m μ hR c hc hcap h64

/-- `host_write_model` with the proved `jam_hash::Blake2b` in place of jam-lean's Blake2b: the
    Blake2b-256 hypothesis is discharged by `Refines.JamHash.Blake2b.blake2b_hashRefines`. -/
theorem host_write_blake2b (gas : U64) (regs : Std.Array U64 13#usize) (m : jam_pvm.memory.Memory)
    (μ : PVM.Memory) (hR : memRel m μ) (c : ctx.AccCtx) (hc : CtxInv c) (hcap : XCap c.x)
    (h64 : 2 ^ 32 < Usize.max) :
    host.accumulate.host_write jam_hash.blake2b.Blake2b.Insts.Jam_hashBlake2b256
      jam_pvm.memory.Memory.Insts.Jam_pvmMemMem gas regs m c ⦃ r =>
      AgreesAcc memRel r (JAM.AccHost.write gas.val (regsOf regs) μ (ctxOf c)) ∧ CtxInv r.2.2.2 ⦄ :=
  host_write_spec _ Refines.JamHash.Blake2b.blake2b_hashRefines _ memRel Refines.JamPvm.memory_memOK
    gas regs m μ hR c hc hcap h64

end Refines.JamAccumulate
