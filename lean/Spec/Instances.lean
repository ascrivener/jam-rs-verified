import JAM.Model
import JamCrypto.RingVerify081

/-! # The Bandersnatch fields of jam-lean's closed model `JAM.crypto`

The only facts about `JAM.crypto` that `lean/Refines/JamSafrole/Instances.lean` uses: its
Bandersnatch fields are the Thin VRF and the GP v0.8.1 ring VRF under `Reading.vectors`, with the
domain 2048. -/

namespace Spec.Instances

open JamCrypto

theorem crypto_bsVerify (s : Ring.Srs) (k x m sg : List UInt8) :
    (JAM.crypto s).bsVerify k x m sg = Bandersnatch.Thin.verify k x m sg .vectors := rfl

theorem crypto_bsOut (s : Ring.Srs) (sg : List UInt8) :
    (JAM.crypto s).bsOut sg = Bandersnatch.Thin.vrfOutput sg := rfl

theorem crypto_bsRingRoot (s : Ring.Srs) (keys : List (List UInt8)) :
    (JAM.crypto s).bsRingRoot keys =
      Ring.root s (Ring.keysetSize Ring.domain081) keys (Ring.Consts.v081 .vectors) := rfl

theorem crypto_bsRingVerify (s : Ring.Srs) (r x m p : List UInt8) :
    (JAM.crypto s).bsRingVerify r x m p = Ring.verify081 s (Ring.keysetSize Ring.domain081) r x m p .vectors := rfl

theorem crypto_bsRingOut (s : Ring.Srs) (p : List UInt8) :
    (JAM.crypto s).bsRingOut p = Bandersnatch.Thin.vrfOutput p := rfl

end Spec.Instances
