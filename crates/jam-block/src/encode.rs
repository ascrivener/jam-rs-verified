//! The hashes a block commits to.

use jam_codec::{
    encode_fixed, encode_hash, encode_nat, encode_var_seq, Encode, Extrinsic, Guarantee, Hash, Header,
    Preimage,
};
use jam_hash::Blake2b256;

/// $\mathcal{H}(\mathcal{E}(\mathbf{H}))$, a header's hash (GP §5; jam-lean `JAM.Header.hash`): Blake2b-256
/// of the full header encoding, seal included.
///
/// Refines `JAM.Header.hash`.
pub fn header_hash<H: Blake2b256>(h: &Header) -> Hash {
    let mut out: Vec<u8> = Vec::new();
    h.encode(&mut out);
    H::hash256(&out)
}

/// $\mathbf{p}$ of GP eq. `extrinsichash`: $\mathcal{E}(\updownarrow[(\mathcal{E}_4(s), \mathcal{H}(\mathbf{d})) \mid
/// (s, \mathbf{d}) \leftarrow \mathbf{E}_P])$, appended to `out`.
fn preimage_part<H: Blake2b256>(xs: &[Preimage], out: &mut Vec<u8>) {
    encode_nat(xs.len() as u64, out);
    let mut i = 0;
    while i < xs.len() {
        encode_fixed(4, xs[i].requester as u64, out);
        let h = H::hash256(&xs[i].blob);
        encode_hash(&h, out);
        i += 1;
    }
}

/// $\mathbf{g}$ of GP eq. `extrinsichash`: $\mathcal{E}(\updownarrow[(\mathcal{H}(\mathbf{r}), \mathcal{E}_4(t),
/// \encodecredentials{a}) \mid (\mathbf{r}, t, a) \leftarrow \mathbf{E}_G])$, appended to `out`.
fn guarantee_part<H: Blake2b256>(xs: &[Guarantee], out: &mut Vec<u8>) {
    encode_nat(xs.len() as u64, out);
    let mut i = 0;
    while i < xs.len() {
        let mut r: Vec<u8> = Vec::new();
        xs[i].report.encode(&mut r);
        let h = H::hash256(&r);
        encode_hash(&h, out);
        encode_fixed(4, xs[i].slot as u64, out);
        encode_var_seq(&xs[i].credential, out);
        i += 1;
    }
}

/// $\mathbf{H}_X = \mathcal{H}(\mathcal{E}(\mathcal{H}^\#(\mathbf{a})))$ (GP v0.8.1 eq. `extrinsichash`), with
/// $\mathbf{a} = [\mathcal{E}_T(\mathbf{E}_T), \mathbf{p}, \mathbf{g}, \mathcal{E}_A(\mathbf{E}_A), \mathcal{E}_D(\mathbf{E}_D)]$:
/// each part is hashed, and the hash of the five hashes is the result.
///
/// Refines `JAM.Extrinsic.hash`.
pub fn extrinsic_hash<H: Blake2b256>(x: &Extrinsic) -> Hash {
    let mut parts: Vec<u8> = Vec::new();
    let mut a: Vec<u8> = Vec::new();
    encode_var_seq(&x.tickets, &mut a);
    encode_hash(&H::hash256(&a), &mut parts);
    let mut p: Vec<u8> = Vec::new();
    preimage_part::<H>(&x.preimages, &mut p);
    encode_hash(&H::hash256(&p), &mut parts);
    let mut g: Vec<u8> = Vec::new();
    guarantee_part::<H>(&x.guarantees, &mut g);
    encode_hash(&H::hash256(&g), &mut parts);
    let mut s: Vec<u8> = Vec::new();
    encode_var_seq(&x.assurances, &mut s);
    encode_hash(&H::hash256(&s), &mut parts);
    let mut d: Vec<u8> = Vec::new();
    x.disputes.encode(&mut d);
    encode_hash(&H::hash256(&d), &mut parts);
    H::hash256(&parts)
}
