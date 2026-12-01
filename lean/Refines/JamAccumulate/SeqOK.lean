import Spec.JamAccumulate.AccPar
import Spec.JamAccumulate.Fits
import Spec.JamAccumulate.PsiA
import Spec.JamAccumulate.Deposit
import Spec.JamAccumulate.RunOut
import Aeneas

/-! # The outer accumulation's hypotheses on jam-lean's run

`acc_par_spec` (Δ*) and `acc_seq_spec` (Δ+) assume these, stated on jam-lean's own values (as
`Spec.Acc.AccFits` is). Each conjunct's docstring names its discharge, one of:
- **physical capacity**: vectors and dictionaries below `usize::MAX` (undischarged; a 64-bit machine);
- **block limits**: gas arithmetic within `i128`, from the block's gas and report limits;
- **the `AcctCap` row**: `EntriesFit` at every round, assumed per block (a capacity bound).
Balances are not assumed here: `acc_par_spec` takes the round's supply bound, which `SeqFits` (so
`AccFits`, discharged by conservation) carries, and `balanceBound_credited` turns it into
`BalanceBound` at each Ψ_A entry. `SeqOK` follows `accSeq`'s recursion round by round, like
`SeqFits`. -/

open Aeneas.Std

namespace Refines.JamAccumulate.Seq

open JAM Spec.Acc

/-- `acc_one_spec`'s remaining hypothesis for service `s` of a round: its accumulation inputs' fetch
    encoding fits a vector. **Discharge:** physical capacity, undischarged; planned from block bounds
    (the inputs are at most the round's transfers plus its digests). (`BalanceBound` of the credited
    state is not assumed: `balanceBound_credited` derives it from the round's supply bound, which
    `SeqFits` carries.) -/
def OneOKJ (T : List DeferredTransfer) (Rr : List WorkReport) (s : Nat) : Prop :=
  (Codec.varSeq AccumulateInput.encode (accInputs T Rr s)).length ≤ Usize.max

/-- Every account of `E` has room for the storage-footprint arithmetic: `entries.size` plus any
    round's per-gas term (at most $(2^{64}-1)/2193$) stays below $2^{64}-1$. A state bound, independent
    of the round's gas. **Discharge:** block import assumes it at every round's state (the `AcctCap`
    row, a capacity bound: fewer than about $1.8 \cdot 10^{19}$ entries per account). It also follows
    (`entriesFit_allRounds`) from `DepositOK` of the first state (threshold and gratis, kept by the
    whole run: `Spec.Acc.allRounds_dep`), `SeqFits` (`BalanceBound` at every round) and `FootprintInv`
    at every round's state, which can fail only by a `forget` after a storage/request key collision
    (`Spec.Acc.requestErase_footprint`); nothing in Lean establishes that last one. -/
def EntriesFit (E : PartialState) : Prop :=
  ∀ k a, E.accounts.get? k = some a → a.entries.size + (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1

/-- **`RoundOK`**: `acc_par_spec`'s hypotheses on jam-lean's round $\Delta_*(E, T, R, F)$, each with its
    discharge:
    1. the transfers and digests fit a vector: physical capacity;
    2. each needed service's inputs encoding fits (`OneOKJ`): physical capacity (see `OneOKJ`);
    3. `EntriesFit E`: the `AcctCap` row (a capacity bound);
    4. the round's transfers $\mathbf{t}'$ fit a vector: physical capacity;
    5. the accumulated services' provisions number below `usize::MAX`: physical capacity;
    6. the merged accounts' request and preimage dictionaries have room for the provisions:
       physical capacity. -/
def RoundOK (params : Params) (entropy : List UInt8) (slot : Nat) (E : PartialState) (T : List DeferredTransfer)
    (Rr : List WorkReport) (F : Std.ExtTreeMap Nat Nat) : Prop :=
  T.length + (Rr.map (·.digests.length)).sum ≤ Usize.max ∧
  (∀ s ∈ neededOf E (ssOf T Rr F), OneOKJ T Rr s) ∧
  EntriesFit E ∧
  ((ssOf T Rr F).flatMap fun s => (accOf params entropy slot E T Rr F s).xfers).length ≤ Usize.max ∧
  ((ssOf T Rr F).map fun s => (accOf params entropy slot E T Rr F s).provisions.size).sum < Usize.max ∧
  ∀ n, collectNew E.accounts ((ssOf T Rr F).map fun s => (accOf params entropy slot E T Rr F s).state.accounts) = .ok n →
    ∀ k a, (mergedOf params entropy slot E T Rr F n).get? k = some a →
      a.entries.size < Usize.max ∧ a.preimages.size + (provsOf params entropy slot E T Rr F).size < Usize.max

/-- The gas arithmetic of a round fits `i128`. **Discharge:** block limits (the gas $g$ is at most
    `max(G_T, G_A·C + Σ χ_Z)` and every gas term is a `u64`), undischarged. -/
def GasFit (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) : Prop :=
  g.natAbs + (t.map (·.gas)).sum + f.values.sum +
    (r.flatMap fun w => w.digests.map (·.gasLimit)).sum < 2 ^ 126

/-- **`SeqOK`**: along jam-lean's `accSeq` run from these arguments, every round satisfies `RoundOK`
    (discharges listed there), its gas arithmetic fits `i128` (`GasFit`, and the post-round sum: block
    limits), and the round's vectors (the report and transfer counts with `svcs`, the next transfers) and
    the run's outputs fit vectors (physical capacity). The outputs are counted by `runOut`, over the
    rounds that complete, so they fit even on a run that a later round fails: the Rust loop appends each
    round's outputs before it runs the next round. On a run that succeeds this is the result's lengths
    (`Spec.Acc.runOut_of_ok`). -/
def SeqOK (params : Params) (entropy : List UInt8) (slot : Nat) :
    Nat → Int → List DeferredTransfer → List WorkReport → PartialState → Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    GasFit g t r f ∧
    r.length + t.length + (r.flatMap fun w => w.digests.map (·.service)).length + f.size ≤ Usize.max ∧
    ((runOut params entropy slot (fuel + 1) g t r e f).1 ≤ Usize.max ∧
      (runOut params entropy slot (fuel + 1) g t r e f).2.1 ≤ Usize.max ∧
      (runOut params entropy slot (fuel + 1) g t r e f).2.2 ≤ Usize.max) ∧
    (match roundSplit g t r e f with
     | (i, tBang, tQ, n) =>
       n = 0 ∨
         (RoundOK params entropy slot e tBang (r.take i) f ∧
          match accPar params entropy slot e tBang (r.take i) f with
          | .ok (eStar, tStar, _, uStar) =>
            (g.natAbs + (tStar.map (·.gas)).sum + (uStar.map (·.2)).sum < 2 ^ 126) ∧
            (tQ ++ tStar).length ≤ Usize.max ∧
            SeqOK params entropy slot fuel (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat))
              (tQ ++ tStar) (r.drop i) eStar ∅
          | .error _ => True))

/-- **`EntriesFit` at every round's state** of jam-lean's `accSeq` run: from `DepositOK` of the first
    state, `FootprintInv` at every round's state (only a `forget` after a storage/request key collision
    breaks it; not established in Lean) and `SeqFits`. Block import no longer uses this route: its
    `AcctCap` row assumes the conclusion directly. -/
theorem entriesFit_allRounds (params : Params) (entropy : List UInt8) (slot fuel : Nat) (g : Int)
    (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState) (f : Std.ExtTreeMap Nat Nat)
    (hd : DepositOK e.accounts)
    (hfp : AllRounds params entropy slot (fun e => FootprintInv e.accounts) fuel g t r e f)
    (hfits : SeqFits params entropy slot fuel g t r e f) :
    AllRounds params entropy slot EntriesFit fuel g t r e f :=
  allRounds_acctCap params entropy slot fuel g t r e f hd hfp hfits

end Refines.JamAccumulate.Seq
