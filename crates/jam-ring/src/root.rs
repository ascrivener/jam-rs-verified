//! The ring root $\mathcal{O}(\mathbf{k})$ (jam-lean `Ring.root`, GP v0.8.1 constants under
//! `Reading.vectors`): the KZG commitments of the ring's $x$, $y$ and selector columns, compressed
//! and concatenated (144 octets).

use crate::curve::{self, Aff, Ext};
use crate::ntt;
use crate::srs::Srs;
use jam_bls12381::g1;
use jam_crypto_field::fr::{self, Fr};

/// Bits of a Bandersnatch scalar.
pub const SCALAR_BITS: usize = 253;

/// The ring domain of GP v0.8.1 (jam-lean `Ring.domain081`).
pub const DOMAIN_081: usize = 2048;

/// The least power of two $\ge m$ (jam-lean `Ring.nextPow2`).
pub fn next_pow2(m: usize) -> usize {
    let mut p: usize = 1;
    let n = ntt::log2(m) + 2;
    let mut i = 0;
    while i < n {
        if p < m {
            p *= 2;
        }
        i += 1;
    }
    p
}

/// The domain size for rings of `n` keys (jam-lean `Ring.domainSize`).
pub fn domain_size(n: usize) -> usize {
    next_pow2(n + 4 + SCALAR_BITS)
}

/// The number of key rows for domain size `dom` (jam-lean `Ring.keysetSize`).
pub fn keyset_size(dom: usize) -> usize {
    dom - 3 - SCALAR_BITS - 1
}

/// The KZG commitment of the column with these evaluations, compressed (jam-lean
/// `Ring.commitColumn`).
pub fn commit_column(srs: &Srs, evals: &[Fr]) -> [u8; 48] {
    let c = ntt::interpolate(evals);
    let mut ks: Vec<[u64; 4]> = Vec::new();
    let mut i = 0;
    while i < c.len() {
        ks.push(fr::to_int(&c[i]));
        i += 1;
    }
    g1::compress(&g1::to_aff(&g1::msm(&srs.g1, &ks)))
}

/// $H, 2H, \dots, 2^{252} H$ (jam-lean `Ring.blindingMultiples`).
pub fn blinding_multiples(h: &Aff) -> Vec<Aff> {
    let mut ps: Vec<Ext> = Vec::new();
    let mut e = curve::to_ext(h);
    let mut i = 0;
    while i < SCALAR_BITS {
        ps.push(e);
        e = curve::dbl_e(&e);
        i += 1;
    }
    curve::normalize(&ps)
}

/// The points column: the decoded keys (the padding point for those that do not decode), padding
/// up to the keyset size, then the blinding multiples (jam-lean `Ring.pointsColumn` of the mapped
/// keys). Keys beyond the keyset size are dropped.
pub fn points_column(dom: usize, keys: &[[u8; 32]], pad: &Aff, h: &Aff) -> Vec<Aff> {
    let ks = keyset_size(dom);
    let nk = if keys.len() < ks { keys.len() } else { ks };
    let mut pts: Vec<Aff> = Vec::new();
    let mut i = 0;
    while i < nk {
        match curve::decode(&keys[i]) {
            Some(p) => pts.push(p),
            None => pts.push(*pad),
        }
        i += 1;
    }
    let mut j = nk;
    while j < ks {
        pts.push(*pad);
        j += 1;
    }
    let bm = blinding_multiples(h);
    let mut k = 0;
    while k < bm.len() {
        pts.push(bm[k]);
        k += 1;
    }
    pts
}

/// The selector column: 1 on the key rows, 0 elsewhere (jam-lean `Ring.selectorColumn`).
pub fn selector_column(dom: usize) -> Vec<Fr> {
    let ks = keyset_size(dom);
    let mut v: Vec<Fr> = Vec::new();
    let mut i = 0;
    while i < dom {
        v.push(if i < ks { fr::one() } else { fr::zero() });
        i += 1;
    }
    v
}

/// The ring commitment of these keys for domain size `dom` (jam-lean `Ring.commitPoints`, with no
/// selector cache).
pub fn commit_points(srs: &Srs, dom: usize, keys: &[[u8; 32]], pad: &Aff, h: &Aff) -> Vec<u8> {
    let pts = points_column(dom, keys, pad, h);
    let mut xs: Vec<Fr> = Vec::new();
    let mut ys: Vec<Fr> = Vec::new();
    let mut i = 0;
    while i < pts.len() {
        xs.push(pts[i].x);
        ys.push(pts[i].y);
        i += 1;
    }
    let mut j = pts.len();
    while j < dom {
        xs.push(fr::zero());
        ys.push(fr::zero());
        j += 1;
    }
    let cx = commit_column(srs, &xs);
    let cy = commit_column(srs, &ys);
    let cs = commit_column(srs, &selector_column(dom));
    let mut out: Vec<u8> = Vec::new();
    let mut k = 0;
    while k < 48 {
        out.push(cx[k]);
        k += 1;
    }
    k = 0;
    while k < 48 {
        out.push(cy[k]);
        k += 1;
    }
    k = 0;
    while k < 48 {
        out.push(cs[k]);
        k += 1;
    }
    out
}

/// $\mathcal{O}(\mathbf{k})$ for rings of up to `ring_size` keys (jam-lean `Ring.root`); empty when
/// the SRS has too few G1 points.
pub fn root_with(srs: &Srs, ring_size: usize, keys: &[[u8; 32]], pad: &Aff, h: &Aff) -> Vec<u8> {
    let dom = domain_size(ring_size);
    if srs.g1.len() < dom {
        return Vec::new();
    }
    commit_points(srs, dom, keys, pad, h)
}

/// The GP v0.8.1 ring root: domain 2048, Draft 35 constants under `Reading.vectors` (jam-lean
/// `Ring.root srs (keysetSize 2048) keys (Consts.v081 .vectors)`, the closed model's `bsRingRoot`).
pub fn root(srs: &Srs, keys: &[[u8; 32]]) -> Vec<u8> {
    root_with(srs, keyset_size(DOMAIN_081), keys, &curve::padding(), &curve::blinding_base())
}
