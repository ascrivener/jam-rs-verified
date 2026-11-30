import Spec.JamAccumulate.AccPar
import Spec.JamAccumulate.Fits
import Spec.JamAccumulate.PsiA
import Aeneas

/-! # The outer accumulation's hypotheses on jam-lean's run

`acc_par_spec` (Δ*) and `acc_seq_spec` (Δ+) assume these, stated on jam-lean's own values (as
`Spec.Acc.AccFits` is): physical capacity (vectors and dictionaries below `usize::MAX`), the fetch
encoding bound, balances below $2^{64}$ at each Ψ_A (`BalanceBound` of the credited state) and gas
arithmetic within `i128`. `SeqOK` follows `accSeq`'s recursion round by round, like `SeqFits`. -/

open Aeneas.Std

namespace Refines.JamAccumulate.Seq

open JAM Spec.Acc

/-- `acc_one_spec`'s hypotheses for service `s` of a round. -/
def OneOKJ (E : PartialState) (T : List DeferredTransfer) (Rr : List WorkReport) (F : Std.ExtTreeMap Nat Nat)
    (s : Nat) : Prop :=
  (∀ a, E.accounts.get? s = some a →
    BalanceBound (creditedState E s a (accInputs T Rr s)).accounts) ∧
  (Codec.varSeq AccumulateInput.encode (accInputs T Rr s)).length ≤ Usize.max ∧
  (∀ k a, E.accounts.get? k = some a →
    a.entries.size + min (accGas T Rr F s) (2 ^ 64 - 1) / 2193 < 2 ^ 64 - 1)

/-- **`RoundOK`**: `acc_par_spec`'s hypotheses on jam-lean's round $\Delta_*(E, T, R, F)$:
    the transfers and digests fit a vector, each needed service's Ψ_A hypotheses (`OneOKJ`), the
    round's transfers $\mathbf{t}'$ fit a vector, and the merged accounts have room for the provisions. -/
def RoundOK (params : Params) (entropy : List UInt8) (slot : Nat) (E : PartialState) (T : List DeferredTransfer)
    (Rr : List WorkReport) (F : Std.ExtTreeMap Nat Nat) : Prop :=
  T.length + (Rr.map (·.digests.length)).sum ≤ Usize.max ∧
  (∀ s ∈ neededOf E (ssOf T Rr F), OneOKJ E T Rr F s) ∧
  ((ssOf T Rr F).flatMap fun s => (accOf params entropy slot E T Rr F s).xfers).length ≤ Usize.max ∧
  ((ssOf T Rr F).map fun s => (accOf params entropy slot E T Rr F s).provisions.size).sum < Usize.max ∧
  ∀ n, collectNew E.accounts ((ssOf T Rr F).map fun s => (accOf params entropy slot E T Rr F s).state.accounts) = .ok n →
    ∀ k a, (mergedOf params entropy slot E T Rr F n).get? k = some a →
      a.entries.size < Usize.max ∧ a.preimages.size + (provsOf params entropy slot E T Rr F).size < Usize.max

/-- The gas arithmetic of a round fits `i128`. -/
def GasFit (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat) : Prop :=
  g.natAbs + (t.map (·.gas)).sum + f.values.sum +
    (r.flatMap fun w => w.digests.map (·.gasLimit)).sum < 2 ^ 126

/-- **`SeqOK`**: along jam-lean's `accSeq` run from these arguments, every round satisfies `RoundOK`,
    its gas arithmetic fits `i128` (`GasFit`), the round's vectors fit (`svcs`, the next transfers),
    and the run's outputs fit vectors. -/
def SeqOK (params : Params) (entropy : List UInt8) (slot : Nat) :
    Nat → Int → List DeferredTransfer → List WorkReport → PartialState → Std.ExtTreeMap Nat Nat → Prop
  | 0, _, _, _, _, _ => True
  | fuel + 1, g, t, r, e, f =>
    GasFit g t r f ∧
    (r.flatMap fun w => w.digests.map (·.service)).length + f.size ≤ Usize.max ∧
    (∀ res, accSeq params entropy slot (fuel + 1) g t r e f = .ok res →
      res.2.2.1.length ≤ Usize.max ∧ res.2.2.2.1.length ≤ Usize.max ∧ res.2.2.2.2.length ≤ Usize.max) ∧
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

end Refines.JamAccumulate.Seq
