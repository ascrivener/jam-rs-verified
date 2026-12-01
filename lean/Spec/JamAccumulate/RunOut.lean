import Spec.JamAccumulate.Fits

/-! # The outputs of $\Delta_+$'s completed rounds

`runOut` counts the yields, gas uses and processed transfers that the rounds of jam-lean's `accSeq` run
output, round by round along the same recursion, whether or not a later round fails: a round counts once
its $\Delta_*$ returns. The Rust `acc_seq` is a loop that appends each round's outputs before running the
next round, so its vectors must have room for these prefix outputs even on a run that later fails;
`Refines.JamAccumulate.Seq.SeqOK` assumes that they fit. On a run that succeeds they are the result's
lengths (`runOut_of_ok`). -/

namespace Spec.Acc

open JAM

/-- The numbers of yields, gas uses and processed transfers output by the completed rounds of
    `accSeq params entropy slot fuel g t r e f`. -/
def runOut (params : Params) (entropy : List UInt8) (slot : Nat) :
    Nat → Int → List DeferredTransfer → List WorkReport → PartialState → Std.ExtTreeMap Nat Nat → Nat × Nat × Nat
  | 0, _, _, _, _, _ => (0, 0, 0)
  | fuel + 1, g, t, r, e, f =>
    match roundSplit g t r e f with
    | (i, tBang, tQ, n) =>
      if n = 0 then (0, 0, 0) else
      match accPar params entropy slot e tBang (r.take i) f with
      | .ok (eStar, tStar, bStar, uStar) =>
        let o := runOut params entropy slot fuel
          (g + ((tStar.map (·.gas)).sum : Nat) - ((uStar.map (·.2)).sum : Nat)) (tQ ++ tStar) (r.drop i) eStar ∅
        (bStar.length + o.1, uStar.length + o.2.1, tBang.length + o.2.2)
      | .error _ => (0, 0, 0)

end Spec.Acc
