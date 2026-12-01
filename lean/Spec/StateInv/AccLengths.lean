import Spec.StateInv.Privileged

/-! # Accumulation keeps the length invariants on $\iota$, $\varphi$ and $\chi_A$ (L1 ι, L3, L4)

jam-lean's accumulation changes the staging set $\iota$, the authorizer queue $\varphi$ and the
assigners $\chi_A$ only through `designate` (Ω_D), `assign` (Ω_A) and `bless` (Ω_B). This file
proves it keeps

* $|\iota| \in \mathbb{V}$ (`validKeyCount C |ι|`): `designate` sets ι to `z` keys only if
  `validKeyCount C z` (`designate_len`);
* $|\varphi| = \mathsf{C}$, each queue of length $\mathsf{Q}$: `assign` overwrites one entry with
  `Q` hashes (`assign_len`);
* $|\chi_A| = \mathsf{C}$: `assign` overwrites one entry, `bless` reads `C` entries (`bless_len`);

every other host call leaves all three unchanged (`dispatch_len`); Ψ_M keeps them in both context
dimensions (`psiM_len`), so Ψ_A (`psiA_len`); Δ* builds ι, φ and χ_A from the services' outcomes
(`accPar_len`); Δ+ and the accumulation STF follow (`accSeq_len`, `accumulate_len`).

All statements are on jam-lean's side. -/

namespace Spec.StateInv

open JAM JAM.AccHost Spec.Acc

/-- The three fields this file is about. -/
def privLen (e : PartialState) : List (List UInt8) × List (List (List UInt8)) × List Nat :=
  (e.staging, e.authQueue, e.assigners)

/-- L1 for ι, L3 and L4, on a partial state. -/
def AccLen (p : Params) (e : PartialState) : Prop :=
  validKeyCount p.coreCount e.staging.length = true ∧ e.authQueue.length = p.coreCount ∧
    (∀ q ∈ e.authQueue, q.length = p.authQueueSize) ∧ e.assigners.length = p.coreCount

theorem AccLen.of_privLen {p : Params} {a b : PartialState} (e : privLen a = privLen b)
    (h : AccLen p b) : AccLen p a := by
  unfold privLen at e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  unfold AccLen; rw [e1, e2, e3]; exact h

theorem length_chunks (k : Nat) (xs : List UInt8) (n : Nat) : (chunks k xs n).length = n := by
  rw [chunks_eq]; simp

section
variable (env : AccEnv) (gas : Nat) (ω : PVM.Regs) (μ : PVM.Memory) (c : AccCtx)

theorem write_pl : privLen (write gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [write_eq]; aa_tac
theorem checkpoint_pl : privLen (checkpoint gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [checkpoint_eq]; aa_tac
theorem yield_pl : privLen (yield gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [yield_eq]; aa_tac
theorem eject_pl : privLen (eject env gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [eject_eq]; aa_tac
theorem upgrade_pl : privLen (upgrade gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [upgrade_eq]; aa_tac
theorem supervisor_pl : privLen (supervisor gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [supervisor_eq]; aa_tac
theorem new_pl : privLen (new env gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [new_eq]; aa_tac
theorem query_pl : privLen (query gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [query_eq]; aa_tac
theorem solicit_pl : privLen (solicit env gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [solicit_eq]; aa_tac
theorem forget_pl : privLen (forget env gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [forget_eq]; aa_tac
theorem provide_pl : privLen (provide gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [provide_eq]; aa_tac
theorem transfer_pl : privLen (transfer env gas ω μ c).ctx.1.state = privLen c.1.state := by
  rw [transfer_eq]; dsimp only
  split
  · aa_tac
  · split <;> aa_tac

/-- **`designate` keeps L1 for ι**: it sets ι to `z` keys only if `z ∈ 𝕍`. -/
theorem designate_len (h : AccLen env.params c.1.state) :
    AccLen env.params (designate env gas ω μ c).ctx.1.state := by
  rw [designate_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · split
      · exact h
      · rename_i hv
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hv
        obtain ⟨_, h2, h3, h4⟩ := h
        exact ⟨by rw [length_chunks]; exact hv.1, h2, h3, h4⟩

/-- **`assign` keeps L3 and L4**: it overwrites one queue with `Q` hashes and one assigner. -/
theorem assign_len (h : AccLen env.params c.1.state) :
    AccLen env.params (assign env gas ω μ c).ctx.1.state := by
  rw [assign_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · split
          · exact h
          · obtain ⟨h1, h2, h3, h4⟩ := h
            refine ⟨h1, by rw [List.length_set]; exact h2, fun q hq => ?_, by rw [List.length_set]; exact h4⟩
            rcases List.mem_or_eq_of_mem_set hq with hq | hq
            · exact h3 q hq
            · rw [hq, length_chunks]

theorem blessAs_length {μ : PVM.Memory} {a C : Nat} {old as : List Nat} (h : blessAs μ a C old = some as)
    (ho : old.length = C) : as.length = C := by
  unfold blessAs at h
  split at h
  · cases h; exact ho
  · cases hr : readMem μ a (4 * C) with
    | none => rw [hr] at h; cases h
    | some b => rw [hr] at h; cases h; simp

theorem blessStep_pl (x : Implications) (C mw vw rw o n : Nat) (as : List Nat) (zs : List (Nat × Nat)) :
    privLen (blessStep x C mw vw rw o n as zs).2.state = privLen x.state ∨
      privLen (blessStep x C mw vw rw o n as zs).2.state = (x.state.staging, x.state.authQueue, as) := by
  unfold blessStep
  dsimp only
  generalize (if mw = 2 ^ 64 - 1 then x.state.manager else mw) = m'
  generalize (if vw = 2 ^ 64 - 1 then x.state.delegator else vw) = v'
  generalize (if rw = 2 ^ 64 - 1 then x.state.registrar else rw) = r'
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **`bless` keeps L4**: it keeps χ_A or reads `C` entries. -/
theorem bless_len (h : AccLen env.params c.1.state) :
    AccLen env.params (bless env gas ω μ c).ctx.1.state := by
  rw [bless_eq]; unfold charged
  split
  · exact h
  · dsimp only
    split
    · rename_i as zs hA _
      rcases blessStep_pl c.1 env.params.coreCount (reg ω 7) (reg ω 9) (reg ω 10) (reg ω 11) (reg ω 12) as zs
        with e | e
      · exact AccLen.of_privLen e h
      · unfold privLen at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        obtain ⟨h1, h2, h3, h4⟩ := h
        unfold AccLen; rw [e1, e2, e3]
        exact ⟨h1, h2, h3, blessAs_length hA h4⟩
    · exact h

/-- **Every host call keeps L1 (ι), L3 and L4** on $x$. -/
theorem dispatch_len (n : Nat) (h : AccLen env.params c.1.state) :
    AccLen env.params (dispatch env n gas ω μ c).ctx.1.state := by
  unfold dispatch
  split
  · rw [hostGas_ctx]; exact h
  · rw [hostGrowHeap_ctx]; exact h
  · rw [hostFetch_ctx]; exact h
  · rw [hostLookup_ctx]; exact h
  · rw [hostRead_ctx]; exact h
  · exact AccLen.of_privLen (write_pl gas ω μ c) h
  · rw [hostInfo_ctx]; exact h
  · exact bless_len env gas ω μ c h
  · exact assign_len env gas ω μ c h
  · exact designate_len env gas ω μ c h
  · exact AccLen.of_privLen (checkpoint_pl gas ω μ c) h
  · exact AccLen.of_privLen (new_pl env gas ω μ c) h
  · exact AccLen.of_privLen (upgrade_pl gas ω μ c) h
  · exact AccLen.of_privLen (transfer_pl env gas ω μ c) h
  · exact AccLen.of_privLen (eject_pl env gas ω μ c) h
  · exact AccLen.of_privLen (query_pl gas ω μ c) h
  · exact AccLen.of_privLen (solicit_pl env gas ω μ c) h
  · exact AccLen.of_privLen (forget_pl env gas ω μ c) h
  · exact AccLen.of_privLen (yield_pl gas ω μ c) h
  · exact AccLen.of_privLen (provide_pl gas ω μ c) h
  · exact AccLen.of_privLen (supervisor_pl gas ω μ c) h
  · split <;> exact h

end

/-! ## Ψ_M and Ψ_A -/

/-- Both dimensions of the context satisfy L1 (ι), L3 and L4. -/
def CtxLen (p : Params) (c : AccCtx) : Prop := AccLen p c.1.state ∧ AccLen p c.2.state

theorem accHostFn_len (env : AccEnv) :
    Spec.Pvm.StepSim (accHostFn env) (accHostFn env) id (fun c _ => CtxLen env.params c) := by
  intro n gas ω μ h hh
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => ?_⟩
  obtain ⟨h1, h2⟩ := hh
  rw [accHostFn_eq]
  dsimp only
  refine ⟨dispatch_len env gas.toNat ω μ h n h1, ?_⟩
  rcases dispatch_y env n gas.toNat ω μ h with e | e <;> rw [e]
  · exact h2
  · exact h1

theorem psiM_len (env : AccEnv) (b : ByteArray) (i : Nat) (gas : UInt64) (a : ByteArray) (c : AccCtx)
    (hc : CtxLen env.params c) : CtxLen env.params (PVM.psiM b i gas a (accHostFn env) c).2.2 :=
  (Spec.Pvm.psiM_sim (accHostFn env) (accHostFn env) id (fun c _ => CtxLen env.params c)
    (accHostFn_len env) b i gas a c (fun _ _ => hc)).2.2.2 0 (Nat.zero_le _)

/-- **Ψ_A keeps L1 (ι), L3 and L4.** -/
theorem psiA_len (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (hd : AccLen params e) :
    AccLen params (psiA params entropy e t s g inputs).state := by
  rw [psiA_eq]
  cases hs : e.accounts.get? s with
  | none => exact hd
  | some a =>
    dsimp only
    have hst : AccLen params (creditedState e s a inputs) := by unfold creditedState; exact hd
    rw [psiARun_eq]
    split
    · exact hst
    · split
      · exact hst
      · dsimp only
        generalize hx : initImplications _ _ _ _ _ = x
        have hc : CtxLen params (x, x) := by
          rw [← hx, initImplications_eq]; exact ⟨hst, hst⟩
        split
        · exact (psiM_len { params, slot := t, entropy, inputs, code := _ } _ _ _ _ _ hc).2
        · exact (psiM_len { params, slot := t, entropy, inputs, code := _ } _ _ _ _ _ hc).2
        · split
          · exact (psiM_len { params, slot := t, entropy, inputs, code := _ } _ _ _ _ _ hc).1
          · exact (psiM_len { params, slot := t, entropy, inputs, code := _ } _ _ _ _ _ hc).1

/-! ## Δ₁, Δ*, Δ+ and the accumulation STF -/

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

theorem accOf_len (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : AccLen params e) (s : Nat) :
    AccLen params (accOf params entropy slot e t r f s).state := by
  unfold accOf
  dsimp only
  rw [discardIfBoth_eq]
  split
  · exact hd
  · rw [oOf_eq]
    split
    · rw [accOne_eq]; exact psiA_len _ _ _ _ _ _ _ hd
    · exact hd

/-- **Δ* keeps L1 (ι), L3 and L4**: ι is the delegator's, each queue is its assigner's, and χ_A
    is built entry by entry over the old length. -/
theorem accPar_len (e : PartialState) (t : List DeferredTransfer) (r : List WorkReport)
    (f : Std.ExtTreeMap Nat Nat) (hd : AccLen params e) (res : PartialState × List DeferredTransfer ×
      List (Nat × List UInt8) × List (Nat × Nat))
    (h : accPar params entropy slot e t r f = .ok res) : AccLen params res.1 := by
  rw [accPar_eq] at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    have ha := accOf_len params entropy slot e t r f hd
    unfold parState
    obtain ⟨_, h2, _, h4⟩ := hd
    refine ⟨(ha e.delegator).1, by simp [h2], fun q hq => ?_, by simp [h4]⟩
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    obtain ⟨_, g2, g3, _⟩ := ha (e.assigners.getD i 0)
    apply g3
    generalize (accOf params entropy slot e t r f (e.assigners.getD i 0)).state.authQueue = l at g2 ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _

/-- **Δ+ keeps L1 (ι), L3 and L4.** -/
theorem accSeq_len : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport)
    (e : PartialState) (f : Std.ExtTreeMap Nat Nat), AccLen params e →
    ∀ res, accSeq params entropy slot fuel g t r e f = .ok res → AccLen params res.2.1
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
          exact accSeq_len fuel _ _ _ eStar ∅ (accPar_len params entropy slot _ _ _ _ hd _ hp) y hs

end

/-- **The accumulation STF keeps L1 (ι), L3 and L4**: from a pre-state with $|\iota| \in \mathbb{V}$,
    $\mathsf{C}$ queues of $\mathsf{Q}$ hashes and $\mathsf{C}$ assigners, jam-lean's `accumulate`
    returns a post-state with the same. -/
theorem accumulate_len (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hd : AccLen params pre.pstate) (res : AccResult)
    (h : accumulate params pre slot reports = .ok res) : AccLen params res.state.pstate := by
  unfold accumulate at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i x hx
    obtain ⟨n, e', b, u, t⟩ := x
    cases h
    exact accSeq_len params pre.entropy slot _ _ _ _ _ _ hd _ hx

end Spec.StateInv
