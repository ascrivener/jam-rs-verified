import JamCrypto.ThinVrf
import Spec.CryptoField

/-! # Characterisation of jam-lean's Bandersnatch constants and helpers

The only facts about `JamCrypto.Bandersnatch` / `JamCrypto.Bandersnatch.Thin` that
`lean/Refines/JamBandersnatch*.lean` and `lean/Refines/JamCryptoField/Fr.lean` use. -/

namespace Spec.Bandersnatch

open JamCrypto JamCrypto.Bandersnatch

theorem q_eq : q = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 := rfl

theorem r_eq : r = 0x1cfb69d4ca675f520cce760202687600ff8f87007419047174fd06b52876e7e1 := rfl

/-- `Bandersnatch.sqrt` is Tonelli–Shanks with $s = 32$, $t = (q - 1) / 2^{32}$, $z = 7$. -/
theorem sqrt_eq (n : Nat) : sqrt n = Modular.sqrtTS q 32
    12208678567578594777604504606729831043093128246378069236549469339647 7 n := rfl

end Spec.Bandersnatch
