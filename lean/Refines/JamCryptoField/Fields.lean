import Refines.JamCryptoField.Mont

/-! # 𝔽_r and 𝔽_q: the modulus constants of `fr.rs` and `fq.rs` -/

open Aeneas Aeneas.Std Result

namespace Refines.JamCryptoField

open jam_crypto_field Bridge

/-- The modulus of 𝔽_r (jam-lean `JamCrypto.Bandersnatch.q`, the BLS12-381 scalar field). -/
def qR : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

theorem fr_modOk : ModOk fr.FR qR := by
  unfold fr.FR
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [limbsVal, Std.Array.make, qR]

/-- The modulus of 𝔽_q (jam-lean `JamCrypto.Fq.P`, the BLS12-381 base field). -/
def qQ : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

set_option exponentiation.threshold 1024 in
theorem fq_modOk : ModOk fq.FQ qQ := by
  unfold fq.FQ
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [limbsVal, Std.Array.make, qQ]

end Refines.JamCryptoField
