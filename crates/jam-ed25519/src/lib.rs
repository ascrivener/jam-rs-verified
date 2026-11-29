//! Ed25519 signature verification $s \in \edsignaturebase_k\langle m \rangle$ (GP v0.8.1 §3.8.2,
//! RFC 8032 §5.1.7) under the ZIP 215 rules, as jam-lean's `JamCrypto.Ed25519.verify`
//! (= `verifyWith zip215`, the `edVerify` that jam-lean's closed model `JAM.crypto` fixes): any
//! encoding of a curve point is accepted, $S < L$ is required, and the cofactored equation
//! $[8]([S]B - R - [k]A) = 0$ is checked.
//!
//! Written from RFC 8032, ZIP 215 and jam-lean only. SHA-512 is a parameter ([`Sha512`]).
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

pub mod decode;
pub mod edwards;
pub mod field;
pub mod scalar;

use jam_bandersnatch::Sha512;

/// Appends octets `off .. off + n` of `s` to `v`. Requires `off + n <= s.len()`.
fn push_range(v: &mut Vec<u8>, s: &[u8], off: usize, n: usize) {
    let mut i = 0;
    while i < n {
        v.push(s[off + i]);
        i += 1;
    }
}

/// $R \frown A \frown m$: the input of the challenge hash, with $R$ the first 32 octets of `sig`.
/// Requires `sig.len() >= 32`.
pub fn challenge_input(key: &[u8], msg: &[u8], sig: &[u8]) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    push_range(&mut v, sig, 0, 32);
    push_range(&mut v, key, 0, key.len());
    push_range(&mut v, msg, 0, msg.len());
    v
}

/// $s \in \edsignaturebase_k\langle m \rangle$ under ZIP 215 (jam-lean `Ed25519.verify`): `key` is
/// 32 octets, `sig` is 64 octets $R \frown S$ with $S < L$, both $A$ (from `key`) and $R$ decode,
/// and $[8]([S]B - R - [k]A) = 0$ for $k = \mathcal{H}_{512}(R \frown A \frown m) \bmod L$.
pub fn verify<H: Sha512>(key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    if key.len() != 32 || sig.len() != 64 {
        return false;
    }
    let s = scalar::from_le_at(sig, 32);
    if !scalar::is_reduced(&s) {
        return false;
    }
    let a = match decode::decode_at(key, 0) {
        Some(a) => a,
        None => return false,
    };
    let r = match decode::decode_at(sig, 0) {
        Some(r) => r,
        None => return false,
    };
    let h = H::sha512(&challenge_input(key, msg, sig));
    let k = scalar::reduce_digest(&h);
    let sb = edwards::smul(&s, &edwards::B);
    let ka = edwards::smul(&k, &a);
    let diff = edwards::sub(&edwards::sub(&sb, &r), &ka);
    edwards::is_zero(&edwards::smul(&scalar::EIGHT, &diff))
}

/// Ed25519 verification $s \in \edsignaturebase_k\langle m \rangle$ as a parameter of the
/// state-transition crates (CLAUDE.md, "Crypto stays a parameter"). [`Zip215`] is the instance
/// proved equal to jam-lean's `Ed25519.verify`.
pub trait EdVerify {
    /// `sig` is a valid Ed25519 signature on `msg` under `key`.
    fn ed_verify(key: &[u8], msg: &[u8], sig: &[u8]) -> bool;
}

/// [`verify`] (ZIP 215) with SHA-512 from `H`, as an [`EdVerify`] instance.
pub struct Zip215<H> {
    _h: core::marker::PhantomData<H>,
}

impl<H: Sha512> EdVerify for Zip215<H> {
    fn ed_verify(key: &[u8], msg: &[u8], sig: &[u8]) -> bool {
        verify::<H>(key, msg, sig)
    }
}
