import Spec.StateInv.AccLengths
import Spec.BlockStats
import Spec.Reports
import JAM.Theorems.Safrole

/-! # The chain invariant's length conditions (L1–L8) and their preservation through block import

Parent-approved (2026-11-30). With $\mathbb{V} = \{3c \mid 2 \le c \le \mathsf{C}\}$ (jam-lean's
`validKeyCount`, GP eq. `valcount`):

* L1: $|\kappa|, |\lambda|, |\iota|, |\gamma_P| \in \mathbb{V}$, each separately. jam-lean's `Params`
  has no $\mathsf{V}$, and `designate` (Ω_D) may set ι to any size in 𝕍, so the sets can differ in
  size across an epoch change. 𝕍 is empty for $\mathsf{C} \le 1$, so L1 is unsatisfiable then.
* L2: $|\alpha| = \mathsf{C}$, each pool at most $\mathsf{O}$;
* L3: $|\varphi| = \mathsf{C}$, each queue of exactly $\mathsf{Q}$;
* L4: $|\chi_A| = \mathsf{C}$;
* L5: $|\gamma_A| \le \mathsf{E}$;
* L6: $\gamma_S$ has $\mathsf{E}$ entries (tickets or keys);
* L7: $|\eta| = 4$;
* L8: $|\beta_H| \le \mathsf{H}$, and each entry's reported map has at most $\mathsf{C}$ entries.

`lengths_preserved` proves jam-lean's `importBlockWith` keeps all of them. -/

namespace Spec.StateInv

open JAM JAM.AccHost Spec.Acc Spec.BlockImport Spec.BlockStats

/-- L1–L8 on a jam-lean state. -/
structure Lengths (p : Params) (σ : State) : Prop where
  /-- L1. -/
  active : validKeyCount p.coreCount σ.active.length = true
  prev : validKeyCount p.coreCount σ.prev.length = true
  staging : validKeyCount p.coreCount σ.staging.length = true
  pending : validKeyCount p.coreCount σ.pending.length = true
  /-- L2. -/
  pools : σ.authPools.length = p.coreCount
  poolSize : ∀ a ∈ σ.authPools, a.length ≤ p.authPoolSize
  /-- L3. -/
  queues : σ.authQueue.length = p.coreCount
  queueSize : ∀ q ∈ σ.authQueue, q.length = p.authQueueSize
  /-- L4. -/
  assigners : σ.assigners.length = p.coreCount
  /-- L5. -/
  accumulator : σ.accumulator.length ≤ p.epochLen
  /-- L6. -/
  sealKeys : σ.sealKeys.length = p.epochLen
  /-- L7. -/
  eta : σ.eta.length = 4
  /-- L8. -/
  history : σ.recent.history.length ≤ p.recentHistoryLen
  reported : ∀ b ∈ σ.recent.history, b.reported.size ≤ p.coreCount

/-- 𝕍 is nonempty only for $\mathsf{C} \ge 2$: a key count in 𝕍 forces it. -/
theorem two_le_of_validKeyCount {C z : Nat} (h : validKeyCount C z = true) : 2 ≤ C := by
  rw [validKeyCount_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

/-! ## Guarantees: $|\mathbf{E}_G| \le \mathsf{C}$ -/

namespace Lengths
open Spec.Reports

theorem guaranteeStep_ok_core {params : Params} {crypto : Crypto} {i : ReportsInput} {δ : Accounts}
    {ρ : AvailAssignments} {rep rep' : OctetSet} {g : Guarantee}
    (h : guaranteeStep params crypto i δ ρ rep g = .ok rep') : g.report.core < params.coreCount := by
  rw [guaranteeStep_eq] at h
  split at h
  · cases h
  · rename_i ks hk
    rw [checkGuarantee_eq] at hk
    split at hk
    · cases hk
    · rename_i hc; exact Classical.not_not.mp hc

theorem firstPass_ok_core {params : Params} {crypto : Crypto} {i : ReportsInput} {δ : Accounts}
    {ρ : AvailAssignments} : ∀ {rep rep' : OctetSet} {xs : List Guarantee},
    firstPass params crypto i δ ρ rep xs = .ok rep' → ∀ g ∈ xs, g.report.core < params.coreCount
  | _, _, [], _ => by simp
  | rep, rep', g :: gs, h => by
    simp only [firstPass] at h
    split at h
    · cases h
    · rename_i r hr
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact guaranteeStep_ok_core hr
      · exact firstPass_ok_core h g' hg'

/-- **A successful guarantees transition has at most $\mathsf{C}$ guarantees**: their cores strictly
    increase (`outOfOrderGuarantee`) and each is below $\mathsf{C}$ (`badCoreIndex`). -/
theorem guarantees_ok_length {params : Params} {crypto : Crypto} {i : ReportsInput} {δ : Accounts}
    {ρ : AvailAssignments} {xs : List Guarantee} {o : ReportsOutput}
    (h : guarantees params crypto i δ ρ xs = .ok o) : xs.length ≤ params.coreCount := by
  rw [guarantees_eq] at h
  split at h
  · cases h
  · rename_i ho
    split at h
    · cases h
    · rename_i rep hrep
      have hc := firstPass_ok_core hrep
      have hp := orderedUniqByNat_pairwise _ _ (by simpa using ho)
      have hn : (xs.map (·.report.core)).Nodup := hp.imp Nat.ne_of_lt
      have hs : xs.map (·.report.core) ⊆ List.range params.coreCount := by
        intro k hk
        simp only [List.mem_map] at hk
        obtain ⟨g, hg, rfl⟩ := hk
        exact List.mem_range.mpr (hc g hg)
      simpa using (hn.subperm hs).length_le

end Lengths

/-! ## The stages -/

/-- Safrole's posterior state is `pre.saf'`. -/
theorem safroleStage_eq {params c σ B dOut saf'} (h : safroleStage params c σ B dOut = .ok saf') :
    ∃ o, safrole params c σ.safrole
      { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList,
        tickets := B.extrinsic.tickets, offenders := dOut.state.offenders.toList } = .ok (saf', o) := by
  unfold safroleStage at h
  obtain ⟨r, hr, h⟩ := bind_ok' h
  obtain ⟨s', o⟩ := r
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  cases h
  exact ⟨o, mapError_ok hr⟩

/-- What the prefix's success gives L1 and L5–L8: Safrole's result and a successful guarantees
    transition on $\mathbf{E}_G$. -/
theorem throughGuarantees_lengths {params c chain σ B pre}
    (h : throughGuarantees params c chain σ B = .ok pre) :
    (∃ (dOut : DisputesOutput) (o : SafroleOutput), safrole params c σ.safrole
      { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList,
        tickets := B.extrinsic.tickets, offenders := dOut.state.offenders.toList } = .ok (pre.saf', o)) ∧
    B.extrinsic.guarantees.length ≤ params.coreCount ∧
    pre.recentDagger = Recent.withParentRoot σ.recent.history B.header.priorStateRoot.toList := by
  rw [throughGuarantees_stages] at h
  obtain ⟨-, -, h⟩ := bind_ok' h
  obtain ⟨dOut, -, h⟩ := bind_ok' h
  obtain ⟨saf', hs, h⟩ := bind_ok' h
  obtain ⟨-, -, h⟩ := bind_ok' h
  obtain ⟨_, -, h⟩ := bind_ok' h
  obtain ⟨gOut, hg, h⟩ := bind_ok' h
  cases h
  obtain ⟨o, ho⟩ := safroleStage_eq hs
  unfold guaranteesStage at hg
  exact ⟨⟨dOut, o, ho⟩, Lengths.guarantees_ok_length (mapError_ok hg), rfl⟩

/-- The fields of σ′ that L1–L8 read. -/
theorem afterGuarantees_lengths {params σ B pre σ' t}
    (h : afterGuarantees params σ B pre = .ok (σ', t)) :
    ∃ acc, accumulate params
        { slot := σ.tau, entropy := pre.saf'.eta.getD 0 [], ready := σ.ready,
          accumulated := σ.accumulated, pstate := σ.partialState } B.header.slot pre.avail = .ok acc ∧
      σ'.staging = acc.state.pstate.staging ∧ σ'.authQueue = acc.state.pstate.authQueue ∧
      σ'.assigners = acc.state.pstate.assigners ∧
      σ'.authPools = authorizations params σ.authPools acc.state.pstate.authQueue B.header.slot
        (B.extrinsic.guarantees.map fun g => (g.report.core, g.report.authorizerHash.toList)) ∧
      σ'.recent = recentHistoryOf params pre.recentDagger σ.recent.belt
        { headerHash := B.header.hash, parentStateRoot := B.header.priorStateRoot.toList,
          accRoot := accOutRoot acc.outputs, slot := B.header.slot,
          reported := B.extrinsic.guarantees.map fun g =>
            (g.report.spec.packageHash.toList, g.report.spec.segmentRoot.toList) } ∧
      σ'.active = pre.saf'.active ∧ σ'.prev = pre.saf'.prev ∧ σ'.pending = pre.saf'.pending ∧
      σ'.accumulator = pre.saf'.accumulator ∧ σ'.sealKeys = pre.saf'.sealKeys ∧
      σ'.eta = pre.saf'.eta := by
  unfold afterGuarantees at h
  obtain ⟨acc, ha, h⟩ := bind_ok' h
  obtain ⟨accs, -, h⟩ := bind_ok' h
  split at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨acc, mapError_ok ha, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Authorizations and recent history -/

/-- **Authorizations keep L2**: $\alpha'$ has $\mathsf{C}$ pools, each the last at most $\mathsf{O}$. -/
theorem authorizations_len (params : Params) (pools queues : List (List (List UInt8))) (slot : Nat)
    (used : List (Nat × List UInt8)) :
    (authorizations params pools queues slot used).length = params.coreCount ∧
      ∀ a ∈ authorizations params pools queues slot used, a.length ≤ params.authPoolSize := by
  unfold authorizations
  refine ⟨by simp, fun a ha => ?_⟩
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨c, -, rfl⟩ := ha
  unfold poolNext
  simp only [List.length_drop]
  omega

theorem withParentRoot_reported (h : List RecentBlock) (r : List UInt8) :
    ∀ b ∈ Recent.withParentRoot h r, ∃ b₀ ∈ h, b.reported = b₀.reported := by
  intro b hb
  unfold Recent.withParentRoot at hb
  split at hb
  · exact ⟨b, hb, rfl⟩
  · rename_i b' hl
    rcases List.mem_append.mp hb with hb | hb
    · exact ⟨b, List.mem_of_mem_dropLast hb, rfl⟩
    · simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨b', List.mem_of_getLast? hl, rfl⟩

/-- **Recent history keeps L8**, given at most $\mathsf{C}$ reported packages in the new block. -/
theorem recentHistoryOf_len (params : Params) (dagger : List RecentBlock) (belt : MMR)
    (i : HistoryInput) (hi : i.reported.length ≤ params.coreCount)
    (hd : ∀ b ∈ dagger, b.reported.size ≤ params.coreCount) :
    (recentHistoryOf params dagger belt i).history.length ≤ params.recentHistoryLen ∧
      ∀ b ∈ (recentHistoryOf params dagger belt i).history, b.reported.size ≤ params.coreCount := by
  unfold recentHistoryOf
  dsimp only
  refine ⟨by simp only [List.length_drop]; omega, fun b hb => ?_⟩
  rcases List.mem_append.mp (List.mem_of_mem_drop hb) with hb | hb
  · exact hd b hb
  · simp only [List.mem_singleton] at hb
    subst hb
    exact Nat.le_trans Std.ExtTreeMap.size_ofList_le hi

/-! ## Block import -/

/-- **Block import preserves L1–L8.** -/
theorem lengths_preserved {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {t : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', t))
    (hl : Lengths params σ) : Lengths params σ' := by
  rw [importBlockWith_eq] at h
  obtain ⟨pre, hpre, hafter⟩ := bind_ok h
  obtain ⟨⟨dOut, o, hsaf⟩, hG, hdag⟩ := throughGuarantees_lengths hpre
  obtain ⟨acc, hacc, e_stg, e_q, e_as, e_pools, e_rec, e_act, e_prev, e_pend, e_acc, e_seal, e_eta⟩ :=
    afterGuarantees_lengths hafter
  have hA : AccLen params acc.state.pstate :=
    accumulate_len params _ _ _ ⟨hl.staging, hl.queues, hl.queueSize, hl.assigners⟩ acc hacc
  obtain ⟨-, -, -, -, hstg, hc1, hc2⟩ := safrole_shape hsaf
  have hstgS : validKeyCount params.coreCount σ.safrole.staging.length = true := hl.staging
  have hpend : validKeyCount params.coreCount pre.saf'.pending.length = true ∧
      validKeyCount params.coreCount pre.saf'.active.length = true ∧
      validKeyCount params.coreCount pre.saf'.prev.length = true := by
    by_cases he : epochChange params σ.safrole
        { slot := B.header.slot, entropy := c.bsOut B.header.vrfSig.toList,
          tickets := B.extrinsic.tickets, offenders := dOut.state.offenders.toList }
    · obtain ⟨a, p, q⟩ := hc1 he
      rw [a, p, q]
      exact ⟨by unfold offendersFilter; rw [List.length_map]; exact hstgS, hl.pending, hl.active⟩
    · obtain ⟨a, p, q⟩ := hc2 he
      rw [a, p, q]
      exact ⟨hl.pending, hl.active, hl.prev⟩
  have hpools := authorizations_len params σ.authPools acc.state.pstate.authQueue B.header.slot
    (B.extrinsic.guarantees.map fun g => (g.report.core, g.report.authorizerHash.toList))
  have hrec := recentHistoryOf_len params pre.recentDagger σ.recent.belt
    { headerHash := B.header.hash, parentStateRoot := B.header.priorStateRoot.toList,
      accRoot := accOutRoot acc.outputs, slot := B.header.slot,
      reported := B.extrinsic.guarantees.map fun g =>
        (g.report.spec.packageHash.toList, g.report.spec.segmentRoot.toList) }
    (by simpa using hG) (by
      rw [hdag]; intro b hb
      obtain ⟨b₀, hb₀, e⟩ := withParentRoot_reported _ _ b hb
      rw [e]; exact hl.reported b₀ hb₀)
  obtain ⟨a1, a2, a3, a4⟩ := hA
  exact {
    active := e_act ▸ hpend.2.1
    prev := e_prev ▸ hpend.2.2
    staging := e_stg ▸ a1
    pending := e_pend ▸ hpend.1
    pools := e_pools ▸ hpools.1
    poolSize := e_pools ▸ hpools.2
    queues := e_q ▸ a2
    queueSize := e_q ▸ a3
    assigners := e_as ▸ a4
    accumulator := e_acc ▸ safrole_accumulator_length hsaf
    sealKeys := e_seal ▸ (safrole_sealKeys_length hsaf).2 hl.sealKeys
    eta := e_eta ▸ (safrole_shape hsaf).2.2.1
    history := e_rec ▸ hrec.1
    reported := e_rec ▸ hrec.2 }

end Spec.StateInv
