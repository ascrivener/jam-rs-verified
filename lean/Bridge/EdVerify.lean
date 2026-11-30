import Bridge.Bytes
import JAM.Crypto

/-! # The Ed25519 parameter of the state-transition crates

`EdVerifyRefines f c`: the one hypothesis on a Rust `EdVerify` instance (its `ed_verify`,
translated by Aeneas as `f`): on every key, message and signature, with a message of at most
`Usize.max - 64` octets, it returns, without panicking, jam-lean's `c.edVerify` of the same octets.

The length guard carries `jam-ed25519`'s `hmsg` (its challenge input $R \frown A \frown m$ is built in
a `Vec`); callers sign fixed-size messages and discharge it. The proved instance
`Refines.JamEd25519.zip215_edVerifyRefines` satisfies it for jam-lean's closed-model crypto. -/

open Aeneas Aeneas.Std Result

namespace Bridge

/-- The hypothesis on a Rust Ed25519 instance. -/
def EdVerifyRefines (f : Slice U8 → Slice U8 → Slice U8 → Result Bool) (c : JAM.Crypto) : Prop :=
  ∀ k m s : Slice U8, m.length + 64 ≤ Usize.max →
    f k m s ⦃ b => b = c.edVerify (sbytes k) (sbytes m) (sbytes s) ⦄

end Bridge
