import Spec.JamAccumulate.Deposit

/-! # The final state of jam-lean's Δ+ run is a round's starting state

`accSeq` succeeds only through its `n = 0` branch, which returns that round's starting state
unchanged (fuel `0` is `.error .fuelExhausted`). So a fact `AllRounds` gives at every round's starting
state also holds of the run's final state (`allRounds_final`), with no further hypothesis. `accumulate`
then changes only `lastAcc`, so a bound on storage entries carries over to the accumulation STF's
post-state (`accumulate_entries_lt`).

All statements are on jam-lean's side. -/

namespace Spec.Acc

open JAM

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- **The final state of a successful Δ+ run satisfies whatever every round's starting state does.** -/
theorem allRounds_final (Q : PartialState → Prop) : ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer)
    (r : List WorkReport) (e : PartialState) (f : Std.ExtTreeMap Nat Nat),
    AllRounds params entropy slot Q fuel g t r e f →
    ∀ res, accSeq params entropy slot fuel g t r e f = .ok res → Q res.2.1
  | 0, _, _, _, _, _, _, _, h => by simp [accSeq] at h
  | fuel + 1, g, t, r, e, f, hq, res, h => by
    rw [accSeq_succ_eq] at h
    dsimp only at h
    obtain ⟨he, hrest⟩ := hq
    dsimp only at hrest
    split at h
    · cases h; exact he
    · rename_i hn
      rcases hrest with hn' | hrest
      · exact absurd hn' hn
      simp only [bind, Except.bind] at h
      cases hp : accPar params entropy slot e (roundSplit g t r e f).2.1
          (r.take (roundSplit g t r e f).1) f with
      | error err => rw [hp] at h; cases h
      | ok x =>
        rw [hp] at h hrest
        obtain ⟨eStar, tStar, bStar, uStar⟩ := x
        dsimp only at h hrest
        cases hs : accSeq params entropy slot fuel _ ((roundSplit g t r e f).2.2.1 ++ tStar)
            (r.drop (roundSplit g t r e f).1) eStar ∅ with
        | error err => rw [hs] at h; cases h
        | ok y =>
          rw [hs] at h
          cases h
          exact allRounds_final Q fuel _ _ _ eStar ∅ hrest y hs

end

/-- **A bound on storage entries at every round's starting state bounds the accumulation STF's
    post-state**: the run's final state is a round's starting state (`allRounds_final`) and
    `accumulate`'s `lastAcc` updates leave `entries` unchanged. -/
theorem accumulate_entries_lt (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport)
    (B : Nat)
    (h : AllRounds params pre.entropy slot
      (fun e => ∀ k a, e.accounts.get? k = some a → a.entries.size < B)
      (accPrep params pre slot reports).2.2 (accPrep params pre slot reports).2.1 []
      (accPrep params pre slot reports).1 pre.pstate pre.pstate.alwaysAcc) :
    ∀ res, accumulate params pre slot reports = .ok res →
      ∀ k a, res.state.pstate.accounts.get? k = some a → a.entries.size < B := by
  intro res hres
  unfold accumulate at hres
  simp only [bind, Except.bind, pure, Except.pure] at hres
  split at hres
  · cases hres
  · rename_i x hx
    obtain ⟨n, e', b, u, t⟩ := x
    cases hres
    have he' := allRounds_final params pre.entropy slot _ _ _ _ _ _ _ h _ hx
    have key : ∀ (L : List (Nat × Nat × Nat × Nat)) (d : Accounts),
        (∀ k a, d.get? k = some a → a.entries.size < B) →
        ∀ k a, (L.foldl (fun (d : Accounts) (p : Nat × Nat × Nat × Nat) =>
          match d.get? p.1 with
          | some a => d.insert p.1 { a with lastAcc := slot }
          | none => d) d).get? k = some a → a.entries.size < B := by
      intro L
      induction L with
      | nil => intro d hd; exact hd
      | cons q qs ih =>
        intro d hd
        rw [List.foldl_cons]
        apply ih
        cases hq : d.get? q.1 with
        | none => exact hd
        | some a =>
          intro k' a' hk
          rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert] at hk
          split at hk
          · cases hk; exact hd q.1 a hq
          · exact hd k' a' (by rw [Std.ExtTreeMap.get?_eq_getElem?]; exact hk)
    exact key _ _ he'

end Spec.Acc
