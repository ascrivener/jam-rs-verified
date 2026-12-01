import Spec.StateInv.Preserved
import Spec.JamAccumulate.FinalState

/-! # S4a and S4b through block import

- S4a (`readyDeps_preserved`): every ready-queue entry keeps at most `J` dependencies. A new entry's
  dependency set is $\mathbf{r}_\mathbf{x}^\mathbf{p} \cup \mathcal{K}(\mathbf{r}_\mathbf{l})$, of size
  at most `J` by `ReportOK`; the queue edit only removes dependencies.
- S4b (`accumulated_preserved`): ξ′ is ξ without its oldest entry plus $P(\mathbf{R}^\ast_{\dots n})$,
  and $|\mathbf{R}^\ast| \le |\mathbf{R}| + |\omega| \le \mathsf{C} + \mathsf{E}\cdot\mathsf{C}$.
  This needs $\mathsf{E} > 0$ (`hE`): with $\mathsf{E} = 0$ and ξ = [] the result has one entry.
- S6c (`footprint_preserved`): given `FootprintInv` at every round's starting state of the block's
  accumulation (`hAC`, the body of block import's undischarged row (A′) `AcctCap`), the run's final state
  has it (`Spec.Acc.allRounds_final`), the `lastAcc` updates keep it, and so does preimage
  integration. -/

namespace Spec.StateInv

open JAM Spec.BlockImport Spec.BlockStats

/-! ## S4a -/

/-- A new entry's dependency set has at most `J` elements. -/
theorem deps_size_le (params : Params) (r : WorkReport) (h : ReportOK params r) :
    (deps r).2.size ≤ params.maxReportDeps := by
  unfold deps
  refine Nat.le_trans Std.ExtTreeSet.size_insertMany_list_le ?_
  have := h.2
  have hk : r.segmentRootLookup.keys.length = r.segmentRootLookup.size := Std.ExtTreeMap.length_keys
  omega

theorem editQueue_snd_le {r : List ReadyEntry} {x : OctetSet} {k : Nat} (hr : ∀ e ∈ r, e.2.size ≤ k)
    {e : ReadyEntry} (he : e ∈ editQueue r x) : e.2.size ≤ k := by
  rw [Spec.Acc.editQueue_eq, List.mem_map] at he
  obtain ⟨e₀, h₀, rfl⟩ := he
  exact Nat.le_trans Std.ExtTreeSet.size_diff_le_size_left (hr e₀ (List.mem_filter.mp h₀).1)

/-- **Accumulation keeps S4a** when every newly available report meets `ReportOK`. -/
theorem accumulate_readyDeps (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (res : AccResult) (h : accumulate params pre slot reports = .ok res)
    (hA : ReadyDeps params pre.ready) (hR : ∀ r ∈ reports, ReportOK params r) :
    ReadyDeps params res.state.ready := by
  rw [Spec.AccTop.accumulate_eq] at h
  cases hs : accSeq params pre.entropy slot (Spec.Acc.accPrep params pre slot reports).2.2
      (Spec.Acc.accPrep params pre slot reports).2.1 [] (Spec.Acc.accPrep params pre slot reports).1
      pre.pstate pre.pstate.alwaysAcc with
  | error e => rw [hs] at h; cases h
  | ok x =>
    rw [hs] at h
    simp only [Except.bind] at h
    cases h
    intro q hq e he
    simp only [Spec.AccTop.accFinish, List.mem_map] at hq
    obtain ⟨idx, -, rfl⟩ := hq
    split at he
    · refine editQueue_snd_le (fun e₁ h₁ => editQueue_snd_le (fun e₂ h₂ => ?_) h₁) he
      rw [List.mem_map] at h₂
      obtain ⟨r, hr, rfl⟩ := h₂
      exact deps_size_le params r (hR r (List.mem_filter.mp hr).1)
    · split at he
      · simp at he
      · refine editQueue_snd_le (fun e₁ h₁ => ?_) he
        rw [List.getD_eq_getElem?_getD] at h₁
        cases hq : pre.ready[idx]? with
        | none => simp [hq] at h₁
        | some q => rw [hq] at h₁; exact hA q (List.mem_of_getElem? hq) e₁ h₁

/-! ## S4b -/

/-- **Accumulation keeps S4b**, given `E > 0`, S4 of the pre-state and at most `C` new reports. -/
theorem accumulate_accumulatedBound (params : Params) (hE : 0 < params.epochLen) (pre : AccState)
    (slot : Nat) (reports : List WorkReport) (res : AccResult) (h : accumulate params pre slot reports = .ok res)
    (hξ : AccumulatedBound params pre.accumulated) (hω : Spec.AccTop.ReadyBound params pre)
    (hR : reports.length ≤ params.coreCount) : AccumulatedBound params res.state.accumulated := by
  rw [Spec.AccTop.accumulate_eq] at h
  cases hs : accSeq params pre.entropy slot (Spec.Acc.accPrep params pre slot reports).2.2
      (Spec.Acc.accPrep params pre slot reports).2.1 [] (Spec.Acc.accPrep params pre slot reports).1
      pre.pstate pre.pstate.alwaysAcc with
  | error e => rw [hs] at h; cases h
  | ok x =>
    rw [hs] at h
    simp only [Except.bind] at h
    cases h
    obtain ⟨hl, hx⟩ := hξ
    refine ⟨?_, fun s hs' => ?_⟩
    · simp only [Spec.AccTop.accFinish, List.length_append, List.length_drop, List.length_singleton]
      omega
    · simp only [Spec.AccTop.accFinish, List.mem_append, List.mem_singleton] at hs'
      rcases hs' with hs' | rfl
      · exact hx s (List.mem_of_mem_drop hs')
      · -- |P(R*_{…n})| ≤ |R*| ≤ |R| + |ω.flatten| ≤ C + E·C
        have h1 : (pkgs ((Spec.Acc.accPrep params pre slot reports).1.take x.1)).size ≤
            ((Spec.Acc.accPrep params pre slot reports).1.take x.1).length := by
          unfold pkgs
          exact Nat.le_trans Std.ExtTreeSet.size_ofList_le (by rw [List.length_map])
        have hw : ∀ l : List WorkReport, Spec.AccTop.wsum (fun _ => 1) l = l.length := fun l => by
          simp [Spec.AccTop.wsum]
        have h2 := Spec.AccTop.accPrep_wsum_le (fun _ => 1) params pre slot reports
        rw [hw, hw, hw, List.length_map] at h2
        have h3 := Spec.AccTop.flatten_length_le pre.ready params.coreCount (fun q hq => (hω.2 q hq).1)
        rw [hω.1] at h3
        have h4 := List.length_take_le' x.1 (Spec.Acc.accPrep params pre slot reports).1
        have h5 : params.coreCount * (params.epochLen + 1) = params.coreCount + params.epochLen * params.coreCount := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.add_comm]
        omega

/-! ## S6c -/

/-- **Accumulation keeps `FootprintInv`** when every round's starting state has it: the run's final
    state is a round's starting state, and the `lastAcc` updates change neither `entries` nor `items`. -/
theorem accumulate_footprint (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (h : Spec.Acc.AllRounds params pre.entropy slot (fun e => Spec.Acc.FootprintInv e.accounts)
      (Spec.Acc.accPrep params pre slot reports).2.2 (Spec.Acc.accPrep params pre slot reports).2.1 []
      (Spec.Acc.accPrep params pre slot reports).1 pre.pstate pre.pstate.alwaysAcc) :
    ∀ res, accumulate params pre slot reports = .ok res → Spec.Acc.FootprintInv res.state.pstate.accounts := by
  intro res hres
  unfold accumulate at hres
  simp only [bind, Except.bind, pure, Except.pure] at hres
  split at hres
  · cases hres
  · rename_i x hx
    obtain ⟨n, e', b, u, t⟩ := x
    cases hres
    have he' := Spec.Acc.allRounds_final params pre.entropy slot _ _ _ _ _ _ _ h _ hx
    have key : ∀ (L : List (Nat × Nat × Nat × Nat)) (d : Accounts), Spec.Acc.FootprintInv d →
        Spec.Acc.FootprintInv (L.foldl (fun (d : Accounts) (p : Nat × Nat × Nat × Nat) =>
          match d.get? p.1 with
          | some a => d.insert p.1 { a with lastAcc := slot }
          | none => d) d) := by
      intro L
      induction L with
      | nil => intro d hd; exact hd
      | cons q qs ih =>
        intro d hd
        rw [List.foldl_cons]
        apply ih
        cases hq : d.get? q.1 with
        | none => exact hd
        | some a => exact footprint_insert hd q.1 (hd q.1 a hq)
    exact key _ _ he'

/-! ## Through block import -/

section

variable {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block} {t : ImportTrace}

/-- The block's newly available reports meet `ReportOK` and number at most `C`, given S1 of σ. -/
theorem avail_reportOK {pre : Pre} (hpre : throughGuarantees params c chain σ B = .ok pre)
    (hρ : RhoBound params σ.avail) :
    pre.avail.length ≤ params.coreCount ∧ ∀ r ∈ pre.avail, ReportOK params r := by
  obtain ⟨⟨_, hd⟩, -, ⟨_, ha⟩, -⟩ := throughGuarantees_outs hpre
  obtain ⟨-, hRl, hRok⟩ := assurances_rhoBound _ _ _ _ _ _ _ ha (disputesTransition_rhoBound hd hρ)
  exact ⟨hRl, hRok⟩

/-- **Block import keeps S4a** (`StateInv.readyDeps`), given S1 of σ. -/
theorem readyDeps_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hρ : RhoBound params σ.avail) (hd : ReadyDeps params σ.ready) : ReadyDeps params σ'.ready := by
  obtain ⟨pre, acc, hpre, hacc, -, e_ready, -⟩ := importBlockWith_acc h
  rw [e_ready]
  exact accumulate_readyDeps params _ _ _ acc hacc hd (avail_reportOK hpre hρ).2

/-- **Block import keeps S4b** (`StateInv.accumulated`), given `E > 0`, S1 and S4 of σ. `hE` is needed:
    with `E = 0` and ξ = [], ξ′ = ξ.drop 1 ++ [P(R*)] has one entry, not `E`. -/
theorem accumulated_preserved (hE : 0 < params.epochLen) (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hρ : RhoBound params σ.avail) (hr : Spec.AccTop.ReadyBound params (accView σ))
    (hξ : AccumulatedBound params σ.accumulated) : AccumulatedBound params σ'.accumulated := by
  obtain ⟨pre, acc, hpre, hacc, -, -, e_acc, -⟩ := importBlockWith_acc h
  rw [e_acc]
  exact accumulate_accumulatedBound params hE _ _ _ acc hacc hξ
    ((readyBound_accView_iff params σ _ rfl).mpr hr) (avail_reportOK hpre hρ).1


/-- **Block import keeps S6c** (`StateInv.footprint`), given `FootprintInv` at every round's starting
    state of the block's accumulation (`hAC`: the body of `Refines.JamBlock.Discharge.AcctCap`, the
    undischarged row (A′)). `hAC` is about this block's accumulation, so chaining needs it at every block. -/
theorem footprint_preserved (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hAC : ∀ p, throughGuarantees params c chain σ B = .ok p →
      Spec.Acc.AllRounds params (accPreOf σ p).entropy B.header.slot (fun e => Spec.Acc.FootprintInv e.accounts)
        (Spec.Acc.accPrep params (accPreOf σ p) B.header.slot p.avail).2.2
        (Spec.Acc.accPrep params (accPreOf σ p) B.header.slot p.avail).2.1 []
        (Spec.Acc.accPrep params (accPreOf σ p) B.header.slot p.avail).1
        (accPreOf σ p).pstate (accPreOf σ p).pstate.alwaysAcc) :
    Spec.Acc.FootprintInv σ'.accounts := by
  obtain ⟨pre, acc, hpre, hacc, -, -, -, e_acc⟩ := importBlockWith_acc h
  rw [e_acc]
  exact integrateProvisions_footprint _ _ (accumulate_footprint params _ _ _ (hAC pre hpre) acc hacc) _

end

end Spec.StateInv
