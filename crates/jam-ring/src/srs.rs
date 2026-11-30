//! The ring SRS file (jam-lean `Ring.Srs.parse`): a little-endian u64 count of G1 points, the G1
//! points (96 octets each, uncompressed zcash encoding, checked on the curve), a u64 count of G2
//! points and the G2 points (192 octets each, kept as octets).

use jam_bls12381::g1;

/// The parsed SRS: $[\tau^i]G_1$ and the encodings of $[\tau^i]G_2$.
pub struct Srs {
    pub g1: Vec<g1::Aff>,
    pub g2: Vec<[u8; 192]>,
}

/// jam-lean's default `maxG1`: at most this many G1 points are decoded.
pub const MAX_G1: u64 = 6145;

/// The little-endian u64 at `off` (requires `off + 8 <= bs.len()`).
pub fn u64_le(bs: &[u8], off: usize) -> u64 {
    let mut v: u64 = 0;
    let mut i = 0;
    while i < 8 {
        v = v * 256 + (bs[off + 7 - i] as u64);
        i += 1;
    }
    v
}

/// Parses the SRS file; `None` where jam-lean's `Srs.parse` throws.
pub fn parse(bs: &[u8]) -> Option<Srs> {
    let len = bs.len();
    if len < 8 {
        return None;
    }
    let n1 = u64_le(bs, 0);
    // jam-lean: size < 8 + 96 n1 + 8
    if len < 16 || n1 > ((len - 16) / 96) as u64 {
        return None;
    }
    let off2 = 8 + 96 * (n1 as usize);
    let cnt = if n1 < MAX_G1 { n1 as usize } else { MAX_G1 as usize };
    let mut pts: Vec<g1::Aff> = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < cnt && ok {
        match g1::decode_uncompressed(bs, 8 + 96 * i) {
            Some(p) => pts.push(p),
            None => ok = false,
        }
        i += 1;
    }
    if !ok {
        return None;
    }
    let n2 = u64_le(bs, off2);
    // jam-lean: size < off2 + 8 + 192 n2
    if n2 > ((len - off2 - 8) / 192) as u64 {
        return None;
    }
    let mut g2: Vec<[u8; 192]> = Vec::new();
    let mut j = 0;
    while j < n2 as usize {
        let o = off2 + 8 + 192 * j;
        let mut e = [0u8; 192];
        let mut k = 0;
        while k < 192 {
            e[k] = bs[o + k];
            k += 1;
        }
        g2.push(e);
        j += 1;
    }
    Some(Srs { g1: pts, g2 })
}
