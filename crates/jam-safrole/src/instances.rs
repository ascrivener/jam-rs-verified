//! The proved Bandersnatch instances of Safrole's VRF traits (GP v0.8.1 Appendix G): the Thin VRF
//! (`jam-bandersnatch`) as [`BsVrf`] and the ring VRF (`jam-ring`) as [`BsRing`]. Their refinement
//! theorems are `Refines.JamSafrole.Instances` (`vrf_refines`, `ring_refines`).
//!
//! The hashes stay parameters: SHA-512 (hash to curve, challenges, the VRF output) and SHAKE128
//! (the ring proof's transcript).

use crate::{BsRing, BsVrf};
use jam_hash::{Sha512, Shake128};
use jam_ring::srs::Srs;

/// The Thin VRF with SHA-512 instance `H`.
pub struct Vrf<H> {
    pub h: H,
}

impl<H: Sha512> BsVrf for Vrf<H> {
    fn bs_verify(key: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
        jam_bandersnatch::thin::verify::<H>(key, ctx, msg, sig)
    }

    fn bs_output(sig: &[u8]) -> [u8; 32] {
        jam_bandersnatch::thin::output::<H>(sig)
    }
}

/// The ring VRF over the parsed SRS `srs` and the ring domain of size `dom` (jam-lean's
/// `JAM.cryptoFor srs dom`; the chain's `ringDomainOf`), with SHA-512 instance `H` and SHAKE128
/// instance `K`. Rings hold up to `keyset_size(dom)` keys. Requires `257 <= dom <= 2^16`.
pub struct Ring<H, K> {
    pub srs: Srs,
    pub dom: usize,
    pub h: H,
    pub k: K,
}

impl<H: Sha512, K: Shake128> BsRing for Ring<H, K> {
    fn ring_root(&self, keys: &[[u8; 32]]) -> Vec<u8> {
        let ring_size = jam_ring::root::keyset_size(self.dom);
        jam_ring::root::root_with(
            &self.srs,
            ring_size,
            keys,
            &jam_ring::curve::padding(),
            &jam_ring::curve::blinding_base(),
        )
    }

    fn ring_verify(&self, root: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> bool {
        let ring_size = jam_ring::root::keyset_size(self.dom);
        jam_ring::verify::verify081::<H, K>(&self.srs, ring_size, root, ctx, msg, proof)
    }

    /// $\mathcal{Y}(p)$ of GP v0.8.1: the Thin VRF's output hash of the proof's output point.
    fn ring_output(&self, proof: &[u8]) -> [u8; 32] {
        jam_bandersnatch::thin::output::<H>(proof)
    }
}
