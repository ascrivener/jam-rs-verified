import JamCrypto.PedersenVrf
import Spec.Bandersnatch

/-! # Characterisation of jam-lean's Pedersen VRF (`JamCrypto.Bandersnatch.Pedersen`)

The only facts about the Pedersen VRF that `lean/Refines/JamBandersnatch/Pedersen.lean` uses:
verification and proof decoding under `Reading.vectors`, restated without `let`s, `guard`s or
`List.all`. -/

namespace Spec.Pedersen

open JamCrypto JamCrypto.Bandersnatch JamCrypto.Bandersnatch.Pedersen

/-- The blinding base under `Reading.vectors`, in extended coordinates. -/
theorem blindingBase_eq : blindingBase .vectors =
    ⟨23335687741101763108036518445642207119627658113885888016488710494487028845889,
     5552214580375038693022409684979828600325210968745774080859660443337357929963, 1,
     23335687741101763108036518445642207119627658113885888016488710494487028845889 *
     5552214580375038693022409684979828600325210968745774080859660443337357929963 % q⟩ := by
  show blindingBaseVectors = _
  unfold blindingBaseVectors; rw [Spec.Bandersnatch.ofAffine_eq]; rfl

/-- The absorbed octets of `vrfTranscript I O ad` followed by $\bar{Y}$. -/
def pedT (I O : Point) (ad : List UInt8) (pk : Point) : List UInt8 :=
  [tagPedersenVrf] ++ Thin.enc64 1 ++ encode I ++ encode O ++ Thin.enc64 ad.length ++ ad ++ encode pk

/-- The challenge of a proof. -/
def pedC (I O : Point) (ad : List UInt8) (pk R Ok : Point) : Nat :=
  Thin.decScalarMod ((Thin.Transcript.mk (pedT I O ad pk ++ ([Thin.tagChallenge] ++ encode R ++ encode Ok))).squeeze
    Thin.challengeLen)

theorem proofChallenge_eq (I O : Point) (ad : List UInt8) (pk R Ok : Point) :
    proofChallenge I O ad pk R Ok = pedC I O ad pk R Ok := rfl

/-- The two verification equations, both sides valid, for the challenge `c`. -/
def pedCheck (I O pk R Ok : Point) (s sb c : Nat) : Bool :=
  curve.valid (curve.add Ok (curve.smul c O)) && curve.valid (curve.smul s I) &&
  curve.valid (curve.add R (curve.smul c pk)) &&
  curve.valid (curve.add (curve.smul s G) (curve.smul sb (blindingBase .vectors))) &&
  curve.eq (curve.add Ok (curve.smul c O)) (curve.smul s I) &&
  curve.eq (curve.add R (curve.smul c pk)) (curve.add (curve.smul s G) (curve.smul sb (blindingBase .vectors)))

/-- `Pedersen.verify` under `Reading.vectors`. -/
theorem verify_eq (I O : Point) (ad : List UInt8) (p : Proof) : verify I O ad p .vectors =
    if (curve.isZero p.pkCom || curve.isZero I || curve.isZero O) = true then false
    else pedCheck I O p.pkCom p.R p.Ok p.s p.sb (pedC I O ad p.pkCom p.R p.Ok) := by
  unfold verify pedCheck
  split
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc, proofChallenge_eq]

/-- `Proof.decode`, restated with `Option.bind`. -/
theorem decode_eq (bs : List UInt8) : Proof.decode bs =
    (if (bs.length == 160) = true then some () else none).bind fun _ =>
      (decode (bs.take 32)).bind fun pk => (decode (Modular.slice bs 32 32)).bind fun R =>
        (decode (Modular.slice bs 64 32)).bind fun Ok =>
          (if (Modular.leToNat (Modular.slice bs 96 32) < r && Modular.leToNat (Modular.slice bs 128 32) < r) = true
            then some () else none).bind fun _ =>
            some { pkCom := pk, R, Ok, s := Modular.leToNat (Modular.slice bs 96 32),
                   sb := Modular.leToNat (Modular.slice bs 128 32) } := by
  unfold Proof.decode
  simp only [guard, bind]
  rfl

theorem tag_eq : tagPedersenVrf = 2 := rfl

end Spec.Pedersen
