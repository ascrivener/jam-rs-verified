import Spec.JamAccumulate.Conservation.RunDispatch
import Spec.JamAccumulate.Conservation.Rounds

/-! # Conservation for the block, given room for `new`'s ids (findings F8)

* `SeqRoom`, `BlockRoom`: every run of every round of `accSeq` (as `accumulate` runs it) has room for
  `new`'s id searches (`AccRoom`);
* `accFits_of_total`: `BalanceBound` of the pre-state gives `AccFits`;
* `accumulate_total_le`: the post-state's total balance is at most the pre-state's. -/

namespace Spec.Acc

open JAM

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- **Excludes the case GP leaves undefined (id range full; check() does not terminate); findings F8, upstream note jam-lean v0.8.1-A77.** Every Δ_1 run of every round of `accSeq` run from
    these arguments has room for `new`'s ids. -/
def SeqRoom : Nat → Int → List DeferredTransfer → List WorkReport → PartialState →
    Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    match roundSplit g t r e f with
    | (i, tBang, tQ, n) =>
      n = 0 ∨
        ((∀ s, AccRoom params entropy slot e tBang (r.take i) f s) ∧
          match accPar params entropy slot e tBang (r.take i) f with
          | .ok (eStar, tStar, _, uStar) =>
            SeqRoom fuel (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat))
              (tQ ++ tStar) (r.drop i) eStar ∅
          | .error _ => True)

end

/-- **Excludes the case GP leaves undefined (id range full; check() does not terminate); findings F8, upstream note jam-lean v0.8.1-A77.** Room for `new`'s ids in every run of the block's
    accumulation. -/
def BlockRoom (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport) : Prop :=
  match accPrep params pre slot reports with
  | (rStar, g, rounds) => SeqRoom params pre.entropy slot rounds g [] rStar pre.pstate pre.pstate.alwaysAcc

theorem seqFits_of_supply_room (params : Params) (entropy : List UInt8) (slot : Nat) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat), SeqRoom params entropy slot fuel g t r e f →
      supply e.accounts t < 2 ^ 64 → SeqFits params entropy slot fuel g t r e f
  | 0, _, _, _, _, _, _, _ => trivial
  | fuel + 1, g, t, r, e, f, hr, h => by
    unfold SeqFits
    unfold SeqRoom at hr
    refine ⟨h, ?_⟩
    have ham := roundSplit_amounts g t r e f
    generalize hrs : roundSplit g t r e f = rs at ham hr
    obtain ⟨i, tB, tQ, n⟩ := rs
    dsimp only at ham hr ⊢
    rcases hr with hn | ⟨hroom, hr⟩
    · left; exact hn
    right
    split
    · rename_i eS tS bS uS hacc
      rw [hacc] at hr
      dsimp only at hr
      apply seqFits_of_supply_room params entropy slot _ _ _ _ _ _ hr
      have := accPar_supply_le params entropy slot e tB (r.take i) f hroom _ _ _ _ hacc
      rw [supply_append] at *
      unfold supply at this h ⊢
      simp only [List.map_append, List.sum_append] at *
      omega
    · trivial

/-- **`AccFits` from `BalanceBound` of the pre-state**, given room for `new`'s ids (findings F8). -/
theorem accFits_of_total (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hroom : BlockRoom params pre slot reports) (h : BalanceBound pre.pstate.accounts) :
    AccFits params pre slot reports := by
  unfold AccFits
  unfold BlockRoom at hroom
  generalize accPrep params pre slot reports = p at hroom
  obtain ⟨rStar, g, rounds⟩ := p
  exact seqFits_of_supply_room params pre.entropy slot rounds g [] rStar pre.pstate _ hroom (by
    unfold supply; unfold BalanceBound at h; simpa using h)

theorem accSeq_total_le_room (params : Params) (entropy : List UInt8) (slot : Nat) :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) n e' b u tD,
      SeqRoom params entropy slot fuel g t r e f →
      accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
      total e'.accounts ≤ supply e.accounts t
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [accSeq] at h
  | fuel + 1, g, t, r, e, f, n, e', b, u, tD, hr, h => by
    rw [accSeq_succ_eq] at h
    unfold SeqRoom at hr
    have ham := roundSplit_amounts g t r e f
    generalize hrs : roundSplit g t r e f = rs at ham h hr
    obtain ⟨i, tB, tQ, k⟩ := rs
    dsimp only at ham h hr
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      unfold supply; omega
    · rename_i hk
      rcases hr with hn | ⟨hroom, hr⟩
      · exact absurd hn hk
      simp only [bind, Except.bind] at h
      split at h
      · simp at h
      · rename_i v hacc
        obtain ⟨eS, tS, bS, uS⟩ := v
        rw [hacc] at hr
        dsimp only at h hr
        split at h
        · simp at h
        · rename_i w hrec
          obtain ⟨j, e'', b', u', tD'⟩ := w
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _⟩ := h
          have h1 := accSeq_total_le_room params entropy slot fuel _ _ _ _ _ _ _ _ _ _ hr hrec
          have h2 := accPar_supply_le params entropy slot e tB (r.take i) f hroom _ _ _ _ hacc
          rw [supply_append] at h1
          unfold supply at h1 h2 ⊢
          omega

/-- **The post-state's total balance is at most the pre-state's**, given room for `new`'s ids
    (findings F8). -/
theorem accumulate_total_le (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (hroom : BlockRoom params pre slot reports) (res : AccResult)
    (h : accumulate params pre slot reports = .ok res) :
    total res.state.pstate.accounts ≤ total pre.pstate.accounts := by
  unfold BlockRoom accPrep at hroom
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
    have := accSeq_total_le_room params pre.entropy slot _ _ _ _ _ _ _ _ _ _ _ hroom hseq
    unfold supply at this
    simpa using this

end Spec.Acc
