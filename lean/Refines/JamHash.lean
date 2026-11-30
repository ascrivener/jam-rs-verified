import Refines.JamHash.Blake2b
import Refines.JamHash.Keccak
import Refines.JamHash.Shake
import Refines.JamHash.Sha512

/-! # jam-hash: the proved hash functions (`crates/jam-hash`)

* `Refines.JamHash.Blake2b.hash256_spec`, `blake2b_hashRefines`: Blake2b-256 = jam-lean's $\mathcal{H}$.
* `Refines.JamHash.Keccak.keccak256_spec`, `keccak_keccakRefines`: Keccak-256 = jam-lean's $\mathcal{H}_K$.
* `Refines.JamHash.Shake.shake128_spec`, `shake_shake128Refines`: SHAKE128 = jam-lean's
  `JamCrypto.Ring.shake128`.
* `Refines.JamHash.Sha512.sha512_spec`, `sha512_sha512Refines`: SHA-512 = jam-lean's `JAM.Sha512.hash`. -/
