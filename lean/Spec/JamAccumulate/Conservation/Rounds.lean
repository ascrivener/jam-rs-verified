import Spec.JamAccumulate.Conservation.Defs

/-! # Conservation across the rounds of Δ_+ and the block

From the per-round inequality (`PerRound`: accPar never raises the supply), every round of jam-lean's
`accSeq` starts with supply at most the first round's (`seqFits_of_supply`), so `AccFits` follows from
`BalanceBound` of the block's pre-state (`accFits_of_total`), and the post-state's total is at most the
pre-state's (`accumulate_total_le`). -/

namespace Spec.Acc

open JAM

/-- One round of Δ_* never raises the supply. -/
def PerRound (params : Params) (entropy : List UInt8) (slot : Nat) : Prop :=
  ∀ e t r f eS tS bS uS, accPar params entropy slot e t r f = .ok (eS, tS, bS, uS) →
    supply eS.accounts tS ≤ supply e.accounts t

theorem partitionXfers_amounts (s : List Nat) (d : Accounts) (t : List DeferredTransfer) (i : List Nat) :
    ((partitionXfers s d t i).1.map (·.amount)).sum + ((partitionXfers s d t i).2.map (·.amount)).sum =
      (t.map (·.amount)).sum := by
  fun_induction partitionXfers s d t i <;> simp_all [List.map_cons, List.sum_cons] <;> omega

/-- The round's partition loses no transfer amount. -/
theorem roundSplit_amounts (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) :
    ((roundSplit g t r e f).2.1.map (·.amount)).sum + ((roundSplit g t r e f).2.2.1.map (·.amount)).sum =
      (t.map (·.amount)).sum := by
  unfold roundSplit
  exact partitionXfers_amounts _ _ t []

theorem supply_append (d : Accounts) (a b : List DeferredTransfer) :
    supply d (a ++ b) = supply d a + (b.map (·.amount)).sum := by
  unfold supply; simp [List.map_append, List.sum_append]; omega

/-- Every round starts with supply below $2^{64}$ if the first does. -/
theorem seqFits_of_supply (params : Params) (entropy : List UInt8) (slot : Nat)
    (hpar : PerRound params entropy slot) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat), supply e.accounts t < 2 ^ 64 →
      SeqFits params entropy slot fuel g t r e f
  | 0, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, h => by
    unfold SeqFits
    refine ⟨h, ?_⟩
    have ham := roundSplit_amounts g t r e f
    generalize hrs : roundSplit g t r e f = rs at ham
    obtain ⟨i, tB, tQ, n⟩ := rs
    dsimp only at ham ⊢
    right
    split
    · rename_i eS tS bS uS hacc
      apply seqFits_of_supply params entropy slot hpar
      have := hpar _ _ _ _ _ _ _ _ hacc
      rw [supply_append] at *
      unfold supply at this h ⊢
      simp only [List.map_append, List.sum_append] at *
      omega
    · trivial

/-- **`AccFits` from `BalanceBound` of the pre-state.** -/
theorem accFits_of_total_of (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hpar : PerRound params pre.entropy slot) (h : BalanceBound pre.pstate.accounts) :
    AccFits params pre slot reports := by
  unfold AccFits
  generalize accPrep params pre slot reports = p
  obtain ⟨rStar, g, rounds⟩ := p
  exact seqFits_of_supply params pre.entropy slot hpar rounds g [] rStar pre.pstate _ (by
    unfold supply; unfold BalanceBound at h; simpa using h)

/-- The state after `accSeq` has total at most the supply it started with. -/
theorem accSeq_total_le (params : Params) (entropy : List UInt8) (slot : Nat)
    (hpar : PerRound params entropy slot) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) n e' b u tD,
      accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
      total e'.accounts ≤ supply e.accounts t
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [accSeq] at h
  | fuel + 1, g, t, r, e, f, n, e', b, u, tD, h => by
    rw [accSeq_succ_eq] at h
    have ham := roundSplit_amounts g t r e f
    generalize hrs : roundSplit g t r e f = rs at ham h
    obtain ⟨i, tB, tQ, k⟩ := rs
    dsimp only at ham h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      unfold supply; omega
    · simp only [bind, Except.bind] at h
      split at h
      · simp at h
      · rename_i v hacc
        obtain ⟨eS, tS, bS, uS⟩ := v
        dsimp only at h
        split at h
        · simp at h
        · rename_i w hrec
          obtain ⟨j, e'', b', u', tD'⟩ := w
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _⟩ := h
          have h1 := accSeq_total_le params entropy slot hpar fuel _ _ _ _ _ _ _ _ _ _ hrec
          have h2 := hpar _ _ _ _ _ _ _ _ hacc
          rw [supply_append] at h1
          unfold supply at h1 h2 ⊢
          omega

/-- A fold whose every step keeps the total keeps the total. -/
theorem total_foldl_keep {β : Type} (step : Accounts → β → Accounts)
    (hstep : ∀ d x, total (step d x) = total d) : ∀ (l : List β) (d : Accounts), total (l.foldl step d) = total d
  | [], _ => rfl
  | x :: xs, d => by simp only [List.foldl_cons]; rw [total_foldl_keep step hstep xs, hstep]

/-- **The post-state's total is at most the pre-state's** (for any pre-state, slot and reports). -/
theorem accumulate_total_le_of (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hpar : PerRound params pre.entropy slot) (res : AccResult)
    (h : accumulate params pre slot reports = .ok res) :
    total res.state.pstate.accounts ≤ total pre.pstate.accounts := by
  unfold accumulate at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hseq
    obtain ⟨n, e', b, u, t⟩ := v
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    dsimp only
    rw [total_foldl_keep _ ?hs]
    case hs =>
      intro d x
      obtain ⟨s, _⟩ := x
      dsimp only
      split
      · rename_i a ha
        have := total_insert d s { a with lastAcc := slot }
        rw [ha] at this
        simp only [weight] at this ⊢
        omega
      · rfl
    have := accSeq_total_le params pre.entropy slot hpar _ _ _ _ _ _ _ _ _ _ _ hseq
    unfold supply at this
    simpa using this

end Spec.Acc
