import Spec.JamAccumulate.Deposit

/-! # The chain invariant's (S5 `stats` pending) bound on $\chi_Z$ (R-c, `StateInv.alwaysAccSize`)

The Rust `accumulate_spec` needs the always-accumulate map $\chi_Z$ to fit a `usize` (its `SeqOK`),
and gas gives no bound because its entries can carry zero gas. This file proves jam-lean's
accumulation keeps $|\chi_Z| \le \lfloor 2^{32}/12 \rfloor$ (parent-approved, 2026-11-30):

* only `bless` (Ω_B) sets $\chi_Z$, and it either keeps it or reads `n` 12-octet entries from
  memory, which succeeds only if `12 n ≤ 2^32` (jam-lean's `Memory.rangeReadable`) (`bless_aa`);
* every other host call keeps it unchanged (`write_aa` … `supervisor_aa`, `dispatch_aa`);
* Ψ_M keeps it in both context dimensions (`psiM_aa`), so Ψ_A (`psiA_aa`); Δ* takes the manager's
  $e^*_Z$ (`accPar_aa`); Δ+ and the accumulation STF follow (`accSeq_aa`, `accumulate_aa`).

All statements are on jam-lean's side. -/

namespace Spec.StateInv

open JAM JAM.AccHost Spec.Acc

/-- ⌊2^32/12⌋. -/
def aaMax : Nat := 2 ^ 32 / 12

/-- R-c: the always-accumulate map has at most ⌊2^32/12⌋ entries. -/
def AABound (e : PartialState) : Prop := e.alwaysAcc.size ≤ aaMax

macro "aa_tac" : tactic => `(tactic| (unfold charged; (repeat' split); all_goals (first | rfl |
  ((simp only [writeStep, upgradeStep, supervisorStep, ejectStep, solicitStep, forgetStep, newStep,
    provideStep, r7, updX, AccHost.panic]; (repeat' split)) <;> rfl))))

section
variable (env : AccEnv) (gas : Nat) (ω : PVM.Regs) (μ : PVM.Memory) (c : AccCtx)

theorem write_aa : (write gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [write_eq]; aa_tac
theorem checkpoint_aa : (checkpoint gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [checkpoint_eq]; aa_tac
theorem yield_aa : (yield gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [yield_eq]; aa_tac
theorem designate_aa : (designate env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [designate_eq]; aa_tac
theorem assign_aa : (assign env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [assign_eq]; aa_tac
theorem eject_aa : (eject env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [eject_eq]; aa_tac
theorem upgrade_aa : (upgrade gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [upgrade_eq]; aa_tac
theorem supervisor_aa : (supervisor gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [supervisor_eq]; aa_tac
theorem new_aa : (new env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [new_eq]; aa_tac
theorem query_aa : (query gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [query_eq]; aa_tac
theorem solicit_aa : (solicit env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [solicit_eq]; aa_tac
theorem forget_aa : (forget env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [forget_eq]; aa_tac
theorem provide_aa : (provide gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [provide_eq]; aa_tac

theorem transfer_aa : (transfer env gas ω μ c).ctx.1.state.alwaysAcc = c.1.state.alwaysAcc := by
  rw [transfer_eq]; dsimp only
  split
  · aa_tac
  · split <;> aa_tac

/-- A successful memory read of `12 n` octets has `n ≤ ⌊2^32/12⌋`. -/
theorem readMem_12 {o n : Nat} {b : List UInt8} (h : readMem μ o (12 * n) = some b) : n ≤ aaMax := by
  unfold readMem at h
  split at h
  · rename_i hr
    unfold PVM.Memory.rangeReadable at hr
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hr
    unfold aaMax
    rcases hr with h0 | ⟨h1, _⟩ <;> omega
  · cases h

/-- `blessStep` keeps $\mathbf{z}$, or sets it to `ofList zs`, of size `n` unless `o` is the
    sentinel. -/
theorem blessStep_aa (x : Implications) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat)) :
    (blessStep x C mw vw rw o n as zs).2.state.alwaysAcc = x.state.alwaysAcc ∨
      ((blessStep x C mw vw rw o n as zs).2.state.alwaysAcc = Std.ExtTreeMap.ofList zs ∧
        (o ≠ 2 ^ 64 - 1 → (Std.ExtTreeMap.ofList zs : Std.ExtTreeMap Nat Nat).size = n)) := by
  unfold blessStep
  dsimp only
  generalize (if mw = 2 ^ 64 - 1 then x.state.manager else mw) = m'
  generalize (if vw = 2 ^ 64 - 1 then x.state.delegator else vw) = v'
  generalize (if rw = 2 ^ 64 - 1 then x.state.registrar else rw) = r'
  split
  · exact Or.inl rfl
  · rename_i h1
    split
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, fun ho => ?_⟩
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        not_not] at h1
      rcases h1.2 with h | h
      · exact absurd h ho
      · exact h

/-- **`bless` keeps the bound**: it keeps $\mathbf{z}$ or sets it from `n` 12-octet entries read
    from memory, and the read succeeds only if `12 n ≤ 2^32`. -/
theorem bless_aa (h : AABound c.1.state) : AABound (bless env gas ω μ c).ctx.1.state := by
  rw [bless_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · rename_i as zs _ hZ
      rcases blessStep_aa c.1 env.params.coreCount (reg ω 7) (reg ω 9) (reg ω 10) (reg ω 11) (reg ω 12) as zs
        with e | ⟨e, hn⟩
      · unfold AABound; rw [e]; exact h
      · unfold AABound; rw [e]
        unfold blessZs at hZ
        split at hZ
        · cases hZ
          exact Nat.le_trans Std.ExtTreeMap.size_ofList_le (by rw [Std.ExtTreeMap.length_toList]; exact h)
        · rename_i ho
          cases hr : readMem μ (reg ω 11) (12 * reg ω 12) with
          | none => rw [hr] at hZ; cases hZ
          | some b => rw [hn ho]; exact readMem_12 μ hr
    · exact h

/-- **Every host call keeps the bound** on $x$. -/
theorem dispatch_aa (n : Nat) (h : AABound c.1.state) : AABound (dispatch env n gas ω μ c).ctx.1.state := by
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact h
  · rw [hostGrowHeap_ctx]; exact h
  · rw [hostFetch_ctx]; exact h
  · rw [hostLookup_ctx]; exact h
  · rw [hostRead_ctx]; exact h
  · unfold AABound; rw [write_aa]; exact h
  · rw [hostInfo_ctx]; exact h
  · exact bless_aa env gas ω μ c h
  · unfold AABound; rw [assign_aa]; exact h
  · unfold AABound; rw [designate_aa]; exact h
  · unfold AABound; rw [checkpoint_aa]; exact h
  · unfold AABound; rw [new_aa]; exact h
  · unfold AABound; rw [upgrade_aa]; exact h
  · unfold AABound; rw [transfer_aa]; exact h
  · unfold AABound; rw [eject_aa]; exact h
  · unfold AABound; rw [query_aa]; exact h
  · unfold AABound; rw [solicit_aa]; exact h
  · unfold AABound; rw [forget_aa]; exact h
  · unfold AABound; rw [yield_aa]; exact h
  · unfold AABound; rw [provide_aa]; exact h
  · unfold AABound; rw [supervisor_aa]; exact h
  · split <;> exact h

end

/-! ## Ψ_M and Ψ_A -/

/-- Both dimensions of the context satisfy the bound. -/
def CtxAA (c : AccCtx) : Prop := AABound c.1.state ∧ AABound c.2.state

theorem accHostFn_aa (env : AccEnv) :
    Spec.Pvm.StepSim (accHostFn env) (accHostFn env) id (fun c _ => CtxAA c) := by
  intro n gas ω μ h hh
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ?_⟩
  obtain ⟨h1, h2⟩ := hh
  rw [accHostFn_eq]
  dsimp only
  refine ⟨dispatch_aa env gas.toNat ω μ h n h1, ?_⟩
  rcases dispatch_y env n gas.toNat ω μ h with e | e <;> rw [e]
  · exact h2
  · exact h1

theorem psiM_aa (env : AccEnv) (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (c : AccCtx)
    (hc : CtxAA c) : CtxAA (PVM.psiM b i gas a (accHostFn env) c).2.2 :=
  (Spec.Pvm.psiM_sim (accHostFn env) (accHostFn env) id (fun c _ => CtxAA c) (accHostFn_aa env)
    b i gas a c (fun _ _ => hc)).2.2.2 0 (Nat.zero_le _)

/-- **Ψ_A keeps the bound.** -/
theorem psiA_aa (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (hd : AABound e) :
    AABound (psiA params entropy e t s g inputs).state := by
  rw [psiA_eq]
  cases hs : e.accounts.get? s with
  | none => exact hd
  | some a =>
    dsimp only
    have hst : AABound (creditedState e s a inputs) := by unfold creditedState; exact hd
    rw [psiARun_eq]
    split
    · exact hst
    · split
      · exact hst
      · dsimp only
        generalize hx : initImplications _ _ _ _ _ = x
        have hc : CtxAA (x, x) := by
          rw [← hx, initImplications_eq]; exact ⟨hst, hst⟩
        split
        · exact (psiM_aa _ _ _ _ _ _ hc).2
        · exact (psiM_aa _ _ _ _ _ _ hc).2
        · split
          · exact (psiM_aa _ _ _ _ _ _ hc).1
          · exact (psiM_aa _ _ _ _ _ _ hc).1

/-! ## Δ₁, Δ*, Δ+ and the accumulation STF -/

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

theorem accOf_aa (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : AABound e) (s : Nat) :
    AABound (accOf params entropy slot e t r f s).state := by
  unfold accOf
  dsimp only
  rw [discardIfBoth_eq]
  split
  · exact hd
  · rw [oOf_eq]
    split
    · rw [accOne_eq]; exact psiA_aa _ _ _ _ _ _ _ hd
    · exact hd

/-- **Δ* keeps the bound**: $\chi'_Z$ is the manager's $e^*_Z$. -/
theorem accPar_aa (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : AABound e) (res : PartialState × List DeferredTransfer ×
      List (Nat × List UInt8) × List (Nat × Nat))
    (h : accPar params entropy slot e t r f = .ok res) : AABound res.1 := by
  rw [accPar_eq] at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact accOf_aa params entropy slot e t r f hd e.manager

/-- **Δ+ keeps the bound.** -/
theorem accSeq_aa : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat), AABound e →
    ∀ res, accSeq params entropy slot fuel g t r e f = .ok res → AABound res.2.1
  | 0, _, _, _, _, _, _, _, h => by simp [accSeq] at h
  | fuel + 1, g, t, r, e, f, hd, res, h => by
    rw [accSeq_succ_eq] at h
    dsimp only at h
    split at h
    · cases h; exact hd
    · simp only [bind, Except.bind] at h
      cases hp : accPar params entropy slot e (roundSplit g t r e f).2.1
          (r.take (roundSplit g t r e f).1) f with
      | error err => rw [hp] at h; cases h
      | ok x =>
        rw [hp] at h
        obtain ⟨eStar, tStar, bStar, uStar⟩ := x
        dsimp only at h
        cases hs : accSeq params entropy slot fuel _ ((roundSplit g t r e f).2.2.1 ++ tStar)
            (r.drop (roundSplit g t r e f).1) eStar ∅ with
        | error err => rw [hs] at h; cases h
        | ok y =>
          rw [hs] at h
          cases h
          exact accSeq_aa fuel _ _ _ eStar ∅ (accPar_aa params entropy slot _ _ _ _ hd _ hp) y hs

end

/-- **The accumulation STF keeps the bound** on $\chi_Z$ (`StateInv.alwaysAccSize`, R-c):
    from a pre-state with at most ⌊2^32/12⌋ always-accumulate entries, jam-lean's `accumulate`
    returns a post-state with at most as many. -/
theorem accumulate_aa (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hd : AABound pre.pstate) (res : AccResult)
    (h : accumulate params pre slot reports = .ok res) : AABound res.state.pstate := by
  unfold accumulate at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i x hx
    obtain ⟨n, e', b, u, t⟩ := x
    cases h
    exact accSeq_aa params pre.entropy slot _ _ _ _ _ _ hd _ hx

end Spec.StateInv
