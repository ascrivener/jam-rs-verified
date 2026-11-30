import JAM.Accumulation

/-! # Balances fit in 64 bits along jam-lean's accumulation (`AccFits`)

The Rust keeps balances in `u64`; jam-lean's are naturals. Ψ_A credits incoming transfers, and Ψ_A's
handler keeps `BalanceBound` (the total balance below 2^64) only if it holds on entry. `AccFits` says
that along jam-lean's own run of `JAM.accumulate`, every round of $\Delta_+$ (`accSeq`) starts with
the **supply** (the total balance plus the pending deferred-transfer amounts) below 2^64. Within a
round, each Ψ_A's credited state has total balance at most the round's supply, so `BalanceBound`
holds at every Ψ_A entry.

It is a hypothesis of the outer accumulation theorem, stated on jam-lean's run (like jam-lean's T2
`ValuesFit`), to be discharged by the conservation theorem (per round: under `BalanceBound` at every
Ψ_A entry, the next round's supply is at most this round's), from `supply pre.pstate.accounts [] < 2^64`.

The round arithmetic (`roundSplit`) and the setup (`accPrep`) are jam-lean's own `let`s, factored out
and proved equal (`accSeq_succ_eq`, `accumulate_eq`). -/

namespace Spec.Acc

open JAM

/-- The total balance $\sum_{a \in \mathbf{d}} (a_b + a_{b'})$ (balance and supervisor balance). -/
def total (d : Accounts) : Nat := d.foldl (fun n _ a => n + a.balance + a.supervisorBalance) 0

/-- The total balance is below 2^64, so every balance fits `u64`. -/
def BalanceBound (d : Accounts) : Prop := total d < 2 ^ 64

/-- The supply: the total balance plus the amounts of the pending deferred transfers. -/
def supply (d : Accounts) (t : List DeferredTransfer) : Nat := total d + (t.map (·.amount)).sum

/-- One round of $\Delta_+$'s split (GP v0.8.1 eq. `accseq`), as `accSeq` computes it: the number of
    reports $i$ that fit in the gas, the transfers accumulated now ($\mathbf{t}^!$) and deferred
    ($\mathbf{t}^Q$), and the work count $n = i + |\mathbf{t}^!| + |\mathbf{f}|$. -/
def roundSplit (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) : Nat × List DeferredTransfer × List DeferredTransfer × Nat :=
  let fixedGas : Int := ((t.map (·.gas)).sum + f.values.sum : Nat)
  let prefixGas (k : Nat) : Int := ((r.take k).flatMap fun w => w.digests.map (·.gasLimit)).sum
  let i := ((List.range (r.length + 1)).filter fun k => prefixGas k + fixedGas ≤ g).getLast?.getD 0
  let svcs := ((r.take i).flatMap fun w => w.digests.map (·.service)) ++ f.keys
  let p := partitionXfers svcs e.accounts t []
  (i, p.1, p.2, i + p.1.length + f.size)

section
variable (params : Params) (entropy : List UInt8) (slot : Nat)

/-- **`SeqFits`**: every round of jam-lean's `accSeq` run from these arguments starts with supply
    below 2^64. -/
def SeqFits : Nat → Int → List DeferredTransfer → List WorkReport → PartialState →
    Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    supply e.accounts t < 2 ^ 64 ∧
      (match roundSplit g t r e f with
       | (i, tBang, tQ, n) =>
         n = 0 ∨
           match accPar params entropy slot e tBang (r.take i) f with
           | .ok (eStar, tStar, _, uStar) =>
             SeqFits fuel (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat))
               (tQ ++ tStar) (r.drop i) eStar ∅
           | .error _ => True)

end

/-- `accumulate`'s setup (GP v0.8.1 §12): the reports to accumulate $\mathbf{R}^\ast$, the gas $g$ and
    the round bound. -/
def accPrep (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport) :
    List WorkReport × Nat × Nat :=
  let E := params.epochLen
  let m := slot % E
  let accumulatedAll : OctetSet := pre.accumulated.foldl .union ∅
  let rBang := reports.filter fun r => r.context.prerequisites.isEmpty ∧ r.segmentRootLookup.isEmpty
  let rQ := editQueue ((reports.filter fun r => !(r.context.prerequisites.isEmpty ∧
    r.segmentRootLookup.isEmpty)).map deps) accumulatedAll
  let q := editQueue ((pre.ready.drop m).flatten ++ (pre.ready.take m).flatten ++ rQ) (pkgs rBang)
  let rStar := rBang ++ readyOrder q
  let e := pre.pstate
  let g : Nat := max params.blockAccGas (params.reportAccGas * params.coreCount + e.alwaysAcc.values.sum)
  (rStar, g, rStar.length + g / Constants.CgasT + 2)

/-- **`AccFits`**: along jam-lean's `accumulate` for these arguments, every round of $\Delta_+$ starts
    with supply below 2^64. -/
def AccFits (params : Params) (pre : AccState) (slot : Nat) (reports : List WorkReport) : Prop :=
  match accPrep params pre slot reports with
  | (rStar, g, rounds) =>
    SeqFits params pre.entropy slot rounds g [] rStar pre.pstate pre.pstate.alwaysAcc

/-- `accSeq`'s round, through `roundSplit`. -/
theorem accSeq_succ_eq (params : Params) (entropy : List UInt8) (slot fuel : Nat) (g : Int)
    (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
    (f : Std.ExtTreeMap Nat Nat) :
    accSeq params entropy slot (fuel + 1) g t r e f =
      match roundSplit g t r e f with
      | (i, tBang, tQ, n) =>
        if n = 0 then .ok (0, e, [], [], [])
        else do
          let (eStar, tStar, bStar, uStar) ← accPar params entropy slot e tBang (r.take i) f
          let gStar : Int := g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat)
          let (j, e', b, u, tDagger) ← accSeq params entropy slot fuel gStar (tQ ++ tStar) (r.drop i) eStar ∅
          return (i + j, e', bStar ++ b, uStar ++ u, tBang ++ tDagger) := by
  rw [accSeq]
  rfl

end Spec.Acc
