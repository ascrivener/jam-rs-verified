import Spec.JamAccumulate.Conservation.RunInv
import Spec.JamAccumulate.Conservation.Trace
import Spec.JamAccumulate.Dispatch

/-! # Conservation: each run's outcome (`RunOut`), given room for `new`'s ids

* `RunRoomRun`, `RunRoom` (findings F8: excludes the case GP leaves undefined): every context at which the run calls its
  host function has `IdRoom`;
* `runOut_psiA`: Ψ_A's outcome meets `RunOut`, given `RunRoom` and that every host call keeps the
  per-run invariant at contexts with room (`StepOK`, proved in `RunDispatch.lean`). -/

namespace Spec.Acc

open JAM PVM AccHost

/-- **Excludes the case GP leaves undefined (id range full; check() does not terminate); findings F8, upstream note jam-lean v0.8.1-A77.** Every context at which `psiARun`'s Ψ_M run calls its
    host function has room for `new`'s id searches. -/
def RunRoomRun (params : Params) (entropy : List UInt8) (st : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) (m : Std.ExtTreeSet Nat) : Prop :=
  match (st.accounts.get? s).bind (·.code) with
  | none => True
  | some c =>
    c.size ≤ Constants.Cmaxservicecodesize →
      callsOKM c 5 (UInt64.ofNat (min g (2 ^ 64 - 1)))
        ⟨(Codec.nat t ++ Codec.nat s ++ Codec.nat inputs.length).toArray⟩
        (accHostFn { params, slot := t, entropy, inputs, code := c })
        (fun c => IdRoom c.1.state.accounts)
        (initImplications st s t entropy m, initImplications st s t entropy m)

/-- The state Ψ_A runs from: `e` with `s`'s incoming transfers credited. -/
def psiAState (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput) : PartialState :=
  let xs := inputs.filterMap fun | .transfer x => some x | _ => none
  let toBal := ((xs.filter (!·.destSupervisor)).map (·.amount)).sum
  let toSup := ((xs.filter (·.destSupervisor)).map (·.amount)).sum
  let a' := { a with balance := a.balance + toBal, supervisorBalance := a.supervisorBalance + toSup }
  { e with accounts := e.accounts.insert s a' }

/-- The modified set Ψ_A starts from. -/
def psiAMod (s : Nat) (inputs : List AccumulateInput) : Std.ExtTreeSet Nat :=
  if (inputs.filterMap fun | .transfer x => some x | _ => none).isEmpty then ∅ else (∅ : Std.ExtTreeSet Nat).insert s

theorem psiA_eq_run (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) :
    psiA params entropy e t s g inputs = match e.accounts.get? s with
      | none => ⟨e, ∅, [], none, 0, ∅⟩
      | some a => psiARun params entropy (psiAState e s a inputs) t s g inputs (psiAMod s inputs) := rfl

/-- **Excludes the case GP leaves undefined (id range full; check() does not terminate); findings F8, upstream note jam-lean v0.8.1-A77.** Room for `new`'s ids throughout Ψ_A's run. -/
def RunRoom (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput) : Prop :=
  match e.accounts.get? s with
  | none => True
  | some a => RunRoomRun params entropy (psiAState e s a inputs) t s g inputs (psiAMod s inputs)

/-- Every host call keeps the per-run invariant at contexts with room. -/
def StepOK (e : PartialState) (j : Nat) (b : Accounts) : Prop :=
  ∀ env n gas ω μ (c : AccCtx), RunInv2 e j b c.1 → IdRoom c.1.state.accounts →
    RunInv2 e j b (dispatch env n gas ω μ c).ctx.1

/-- The invariant of both dimensions survives Ψ_M's run. -/
theorem runInv2_psiM (e : PartialState) (j : Nat) (b : Accounts) (hstep : StepOK e j b)
    (code : ByteArray) (gas : UInt64) (args : ByteArray) (env : AccEnv) (x : Implications)
    (hx : RunInv2 e j b x)
    (hc : callsOKM code 5 gas args (accHostFn env) (fun c => IdRoom c.1.state.accounts) (x, x)) :
    RunInv2 e j b (psiM code 5 gas args (accHostFn env) (x, x)).2.2.1 ∧
      RunInv2 e j b (psiM code 5 gas args (accHostFn env) (x, x)).2.2.2 := by
  apply psiM_ctx_inv_calls code 5 gas args (x, x) (fun c => IdRoom c.1.state.accounts)
    (fun c => RunInv2 e j b c.1 ∧ RunInv2 e j b c.2) (accHostFn env) _ ⟨hx, hx⟩ hc
  intro h g ω μ c hr hq
  rw [accHostFn_eq]
  refine ⟨hstep env h g.toNat ω μ c hq.1 hr, ?_⟩
  rcases dispatch_y env h g.toNat ω μ c with e' | e'
  · show RunInv2 e j b (dispatch env h g.toNat ω μ c).ctx.2; rw [e']; exact hq.2
  · show RunInv2 e j b (dispatch env h g.toNat ω μ c).ctx.2; rw [e']; exact hq.1

/-! ## The start of a run -/

theorem newPart_zero_of_keys (d : Accounts) (e : PartialState)
    (h : ∀ k, d.contains k = true → e.accounts.contains k = true) : newPart d e = 0 := by
  rw [newPart_eq_sum e [] d List.nodup_nil (fun k hk he => by rw [h k hk] at he; cases he) (fun _ h => by cases h)]
  rfl

theorem psiAState_get (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput) (q : Nat)
    (hq : q ≠ s) : (psiAState e s a inputs).accounts.get? q = e.accounts.get? q := by
  unfold psiAState; exact get_insert_ne _ _ _ _ hq

theorem psiAState_E (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput)
    (ha : e.accounts.get? s = some a) (q : Nat) :
    effectiveSupervisor (psiAState e s a inputs).accounts q = effectiveSupervisor e.accounts q := by
  unfold psiAState; dsimp only; refine E_insert_same e.accounts s a _ ha ?_ ?_ ?_ q <;> rfl

theorem psiAState_contains (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput)
    (ha : e.accounts.get? s = some a) (q : Nat) :
    (psiAState e s a inputs).accounts.contains q = e.accounts.contains q := by
  rw [contains_eq_isSome, contains_eq_isSome]
  by_cases hq : q = s
  · subst hq; unfold psiAState; rw [get_insert_self, ha]; rfl
  · rw [psiAState_get _ _ _ _ _ hq]

/-- The per-run invariant holds of Ψ_A's initial implications. -/
theorem runInv2_init (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput)
    (t : Nat) (entropy : List UInt8) (ha : e.accounts.get? s = some a) :
    RunInv2 e s (psiAState e s a inputs).accounts
      (initImplications (psiAState e s a inputs) s t entropy (psiAMod s inputs)) := by
  have hst := psiAState_contains e s a inputs ha
  have hin : SId ≤ Num.decodeLE ((Blake2b.hash256 ⟨(Codec.nat s ++ entropy ++ Codec.nat t).toArray⟩).toList.take 4) %
        (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8) + Constants.Cminpublicindex ∧
      Num.decodeLE ((Blake2b.hash256 ⟨(Codec.nat s ++ entropy ++ Codec.nat t).toArray⟩).toList.take 4) %
        (2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8) + Constants.Cminpublicindex < SId + NId := by
    constructor
    · exact Nat.le_add_left _ _
    · have := Nat.mod_lt (Num.decodeLE ((Blake2b.hash256 ⟨(Codec.nat s ++ entropy ++ Codec.nat t).toArray⟩).toList.take 4))
        (show 2 ^ 32 - Constants.Cminpublicindex - 2 ^ 8 > 0 by decide)
      show _ < Constants.Cminpublicindex + (2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex)
      have : (2 : Nat) ^ 32 - Constants.Cminpublicindex - 2 ^ 8 = 2 ^ 32 - 2 ^ 8 - Constants.Cminpublicindex := by decide
      omega
  refine ⟨rfl, by rw [ha]; rfl, ?_, ?_, ?_, ?_, checkId_range _ _ _ hin, ?_, ?_⟩
  · show ((psiAState e s a inputs).accounts.get? s).isSome
    unfold psiAState; rw [get_insert_self]; rfl
  · intro q _ hc
    left
    show s = q
    have hc' : (psiAMod s inputs).contains q = true := hc
    unfold psiAMod at hc'
    split at hc'
    · simp at hc'
    · rw [Std.ExtTreeSet.contains_insert] at hc'
      simpa [Nat.compare_eq_eq] using hc'
  · intro q _ hE
    right
    show s = effectiveSupervisor e.accounts q
    have : effectiveSupervisor (psiAState e s a inputs).accounts q = s := hE
    rw [psiAState_E e s a inputs ha] at this
    exact this.symm
  · intro q hq hn
    have hn' : (psiAState e s a inputs).accounts.get? q = none := hn
    have : (psiAState e s a inputs).accounts.contains q = true := by
      rw [hst, contains_eq_isSome]; exact hq
    rw [contains_eq_isSome, hn'] at this; cases this
  · intro hr
    exact checkId_free _ hr _ hin
  · intro P _
    show oldPart (psiAState e s a inputs).accounts e P + newPart (psiAState e s a inputs).accounts e + 0 ≤
      oldPart (psiAState e s a inputs).accounts e P
    rw [newPart_zero_of_keys _ _ (fun k hk => by rw [hst] at hk; exact hk)]
    omega

/-! ## The end of a run -/

/-- What `RunOut` needs of an outcome, against the run's starting accounts `b`. -/
def OutOK (e : PartialState) (j : Nat) (b : Accounts) (o : AccOut) : Prop :=
  (∀ q, (e.accounts.get? q).isSome → o.modified.contains q = true → j = q ∨ j = effectiveSupervisor e.accounts q) ∧
    ∀ P, Covers e o.modified P →
      oldPart o.state.accounts e P + newPart o.state.accounts e + (o.xfers.map (·.amount)).sum ≤ oldPart b e P

theorem outOK_of (e : PartialState) (j : Nat) (b : Accounts) (X : Implications) (h : RunInv2 e j b X)
    (o : AccOut) (h1 : o.state = X.state) (h2 : o.modified = X.modified) (h3 : o.xfers = X.xfers) :
    OutOK e j b o := by
  refine ⟨?_, ?_⟩
  · rw [h2]; exact h.owned
  · rw [h1, h2, h3]; exact h.value

theorem outOK_psiAState (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (a : ServiceAccount) (inputs : List AccumulateInput) (ha : e.accounts.get? s = some a)
    (hstep : StepOK e s (psiAState e s a inputs).accounts)
    (hroom : RunRoomRun params entropy (psiAState e s a inputs) t s g inputs (psiAMod s inputs)) :
    OutOK e s (psiAState e s a inputs).accounts
      (psiARun params entropy (psiAState e s a inputs) t s g inputs (psiAMod s inputs)) := by
  have h0 := runInv2_init e s a inputs t entropy ha
  unfold RunRoomRun at hroom
  unfold psiARun
  dsimp only
  split
  · exact outOK_of _ _ _ _ h0 _ rfl rfl rfl
  · rename_i c hc
    rw [hc] at hroom
    dsimp only at hroom
    split
    · exact outOK_of _ _ _ _ h0 _ rfl rfl rfl
    · rename_i hsz
      have hI := runInv2_psiM e s _ hstep c _ _ _ _ h0 (hroom (by omega))
      generalize psiM c 5 _ _ _ _ = r at hI ⊢
      obtain ⟨u, o, x, y⟩ := r
      obtain ⟨hx, hy⟩ := hI
      dsimp only
      split
      · exact outOK_of _ _ _ _ hy _ rfl rfl rfl
      · exact outOK_of _ _ _ _ hy _ rfl rfl rfl
      · split
        · exact outOK_of _ _ _ _ hx _ rfl rfl rfl
        · exact outOK_of _ _ _ _ hx _ rfl rfl rfl

/-- The incoming transfers' total in Ψ_A's inputs. -/
def inSum (inputs : List AccumulateInput) : Nat :=
  ((inputs.filterMap fun | .transfer x => some x | _ => none).map (·.amount)).sum

theorem sum_filter_split_c (l : List DeferredTransfer) :
    ((l.filter (!·.destSupervisor)).map (·.amount)).sum + ((l.filter (·.destSupervisor)).map (·.amount)).sum =
      (l.map (·.amount)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : x.destSupervisor <;> simp [List.filter_cons, hx] <;> omega

theorem oldPart_psiAState (e : PartialState) (s : Nat) (a : ServiceAccount) (inputs : List AccumulateInput)
    (ha : e.accounts.get? s = some a) (P : Nat → Bool) :
    oldPart (psiAState e s a inputs).accounts e P ≤ oldPart e.accounts e P + inSum inputs := by
  rw [oldPart_split _ e P s, oldPart_split e.accounts e P s]
  have hm : ((e.accounts.keys.filter P).map fun q => if q = s then 0 else wAt (psiAState e s a inputs).accounts q) =
      ((e.accounts.keys.filter P).map fun q => if q = s then 0 else wAt e.accounts q) := by
    apply List.map_congr_left; intro q _
    by_cases hq : q = s
    · simp [hq]
    · simp only [hq, ↓reduceIte]; exact W_of_get (psiAState_get e s a inputs q hq)
  rw [hm]
  have hw : wAt (psiAState e s a inputs).accounts s = wAt e.accounts s + inSum inputs := by
    unfold psiAState inSum; dsimp only
    rw [wAt_insert_self]; unfold wAt; rw [ha]; unfold weight; dsimp only
    have := sum_filter_split_c (inputs.filterMap fun | .transfer x => some x | _ => none)
    omega
  split <;> omega

theorem newPart_e (e : PartialState) : newPart e.accounts e = 0 :=
  newPart_zero_of_keys _ _ (fun _ h => h)

/-- **Ψ_A's outcome** (given room for `new`'s ids and the per-call invariant): only accounts `j` owns
    are modified, and value plus the new transfers is at most the input value plus the incoming
    transfers. -/
theorem outOK_psiA (params : Params) (entropy : List UInt8) (e : PartialState) (t s g : Nat)
    (inputs : List AccumulateInput)
    (hstep : ∀ a, e.accounts.get? s = some a → StepOK e s (psiAState e s a inputs).accounts)
    (hroom : RunRoom params entropy e t s g inputs) :
    (∀ q, (e.accounts.get? q).isSome → (psiA params entropy e t s g inputs).modified.contains q = true →
        s = q ∨ s = effectiveSupervisor e.accounts q) ∧
      ∀ P, Covers e (psiA params entropy e t s g inputs).modified P →
        oldPart (psiA params entropy e t s g inputs).state.accounts e P +
          newPart (psiA params entropy e t s g inputs).state.accounts e +
          ((psiA params entropy e t s g inputs).xfers.map (·.amount)).sum ≤
        oldPart e.accounts e P + (if (e.accounts.get? s).isSome then inSum inputs else 0) := by
  rw [psiA_eq_run]
  unfold RunRoom at hroom
  cases ha : e.accounts.get? s with
  | none =>
    refine ⟨fun q _ hc => by simp at hc, fun P _ => ?_⟩
    show oldPart e.accounts e P + newPart e.accounts e + 0 ≤ oldPart e.accounts e P + 0
    rw [newPart_e]
  | some a =>
    rw [ha] at hroom
    dsimp only at hroom ⊢
    obtain ⟨h1, h2⟩ := outOK_psiAState params entropy e t s g a inputs ha (hstep a ha) hroom
    refine ⟨h1, fun P hP => ?_⟩
    have := h2 P hP
    have := oldPart_psiAState e s a inputs ha P
    simp only [Option.isSome_some, ↓reduceIte]
    omega

/-! ## Δ_1 -/

/-- Δ_1's Ψ_A inputs for service `s`. -/
def runInputs (t : List DeferredTransfer) (r : List WorkReport) (s : Nat) : List AccumulateInput :=
  (t.filter (·.dest == s)).map AccumulateInput.transfer ++
    r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
      AccumulateInput.operand
        { packageHash := w.spec.packageHash, segmentRoot := w.spec.segmentRoot,
          authorizer := w.authorizerHash, payloadHash := d.payloadHash, gasLimit := d.gasLimit,
          authTrace := w.authTrace, result := d.result }

/-- Δ_1's gas for service `s`. -/
def runGas (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) : Nat :=
  f.getD s 0 + ((t.filter (·.dest == s)).map (·.gas)).sum +
    (r.flatMap fun w => (w.digests.filter (·.service == s)).map (·.gasLimit)).sum

theorem accOne_eq_run (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) :
    accOne params entropy slot e t r f s = psiA params entropy e slot s (runGas t r f s) (runInputs t r s) := rfl

/-- **Excludes the case GP leaves undefined (id range full; check() does not terminate); findings F8, upstream note jam-lean v0.8.1-A77.** Room for `new`'s ids throughout service `s`'s Δ_1 run. -/
def AccRoom (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat) : Prop :=
  RunRoom params entropy e slot s (runGas t r f s) (runInputs t r s)

theorem inSum_runInputs (t : List DeferredTransfer) (r : List WorkReport) (s : Nat) :
    inSum (runInputs t r s) = ((t.filter (·.dest == s)).map (·.amount)).sum := by
  unfold inSum runInputs
  rw [List.filterMap_append]
  have h2 : ((r.flatMap fun w => (w.digests.filter (·.service == s)).map fun d =>
      AccumulateInput.operand
        { packageHash := w.spec.packageHash, segmentRoot := w.spec.segmentRoot,
          authorizer := w.authorizerHash, payloadHash := d.payloadHash, gasLimit := d.gasLimit,
          authTrace := w.authTrace, result := d.result }).filterMap
        fun | .transfer x => some x | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]; intro a ha
    simp only [List.mem_flatMap, List.mem_map] at ha
    obtain ⟨_, _, _, _, rfl⟩ := ha; rfl
  have h1 : (((t.filter (·.dest == s)).map AccumulateInput.transfer).filterMap
      fun | .transfer x => some x | _ => none) = t.filter (·.dest == s) := by
    rw [List.filterMap_map]; exact List.filterMap_some
  rw [h1, h2, List.append_nil]

/-- **Each run's outcome meets `RunOut`**, given room for `new`'s ids and the per-call invariant. -/
theorem runOut_accOne (params : Params) (entropy : List UInt8) (slot : Nat) (e : PartialState)
    (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) (s : Nat)
    (hstep : ∀ a, e.accounts.get? s = some a → StepOK e s (psiAState e s a (runInputs t r s)).accounts)
    (hroom : AccRoom params entropy slot e t r f s) :
    RunOut e t s (accOne params entropy slot e t r f s) := by
  rw [accOne_eq_run]
  obtain ⟨h1, h2⟩ := outOK_psiA params entropy e slot s (runGas t r f s) (runInputs t r s) hstep hroom
  refine ⟨h1, fun P hP => ?_⟩
  have := h2 P hP
  unfold credit
  rw [inSum_runInputs] at this
  exact this

end Spec.Acc
