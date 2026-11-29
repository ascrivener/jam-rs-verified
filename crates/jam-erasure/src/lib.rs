//! Erasure coding of the Gray Paper v0.8.1, Appendix H: systematic Reed–Solomon over
//! $\mathrm{GF}(2^{16})$, written in the subset of Rust that Aeneas translates. Each public function
//! is proved equal to its jam-lean definition (`JAM.Erasure`) in `lean/Refines/JamErasure.lean`.
//!
//! The structure follows jam-lean's model function by function (`lagrange`, `interpolate`,
//! `encodeWith`, `encode`, `recover`), so the refinement proofs are direct. The field arithmetic
//! is the one place the code differs in method: jam-lean multiplies through logarithm tables of
//! 65535 entries, built by loops; here products are computed by shift-and-add and inverses by
//! square-and-multiply, and the Cantor-basis conversions by the 16 basis vectors (and the 16
//! columns of the inverse map). `lean/Spec/JamErasure.lean` proves jam-lean's table-based
//! operations equal to these on every 16-bit input, from jam-lean's Mathlib proofs
//! (`proofs/ErasureProofs`).
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains. Out-of-range reads that jam-lean
//! writes as `getD … 0` are written as explicit bounds checks returning 0.

/// $x^{16} + x^5 + x^3 + x^2 + 1$ (GP §H.2), the field polynomial.
const POLY: u32 = 0x1002D;

/// $\alpha \cdot x$ for $x < 2^{16}$ in the polynomial basis: shift, and reduce by the field
/// polynomial when bit 16 is set.
fn xtime(x: u32) -> u32 {
    let y = x << 1;
    if y & 0x10000 != 0 {
        y ^ POLY
    } else {
        y
    }
}

/// Addition (and subtraction) in characteristic 2: exclusive or.
///
/// Refines `JAM.Erasure.GF.add`.
pub fn gf_add(a: u16, b: u16) -> u16 {
    a ^ b
}

/// Multiplication in $\mathrm{GF}(2^{16})$, by shift-and-add over the 16 bits of `b`.
///
/// Refines `JAM.Erasure.GF.mul`.
pub fn gf_mul(a: u16, b: u16) -> u16 {
    let mut r: u32 = 0;
    let mut x: u32 = a as u32;
    let bb: u32 = b as u32;
    let mut n: u32 = 0;
    while n < 16 {
        if (bb >> n) & 1 == 1 {
            r ^= x;
        }
        x = xtime(x);
        n += 1;
    }
    r as u16
}

/// The multiplicative inverse, $a^{2^{16} - 2}$ by square-and-multiply.
///
/// jam-lean's `GF.inv` returns 1 at 0 (its logarithm table reads 0 there); this function does the
/// same, so that the two agree on every input.
///
/// Refines `JAM.Erasure.GF.inv`.
pub fn gf_inv(a: u16) -> u16 {
    if a == 0 {
        return 1;
    }
    let e: u32 = 65534;
    let mut r: u16 = 1;
    let mut x: u16 = a;
    let mut n: u32 = 0;
    while n < 16 {
        if (e >> n) & 1 == 1 {
            r = gf_mul(r, x);
        }
        x = gf_mul(x, x);
        n += 1;
    }
    r
}

/// The Cantor basis $v_0 \ldots v_{15}$ (GP §H.2) in the polynomial basis.
const CANTOR: [u16; 16] = [
    0x0001, 0xACCA, 0x3C0E, 0x163E, 0xC582, 0xED2E, 0x914C, 0x4012, 0x6C98, 0x10D8, 0x6A72, 0xB900,
    0xFDB8, 0xFB34, 0xFF38, 0x991E,
];

/// The inverse of the Cantor-basis map: entry $j$ is the word whose field element is $2^j$
/// (i.e. $\alpha^j$).
const CANTOR_INV: [u16; 16] = [
    1, 18064, 26072, 25296, 22324, 17904, 21432, 7736, 31918, 20024, 26376, 49756, 31332, 40620,
    4388, 21050,
];

/// The $\mathbb{F}_2$-linear map sending bit $j$ of `m` to `cols[j]`.
fn linear(cols: &[u16; 16], m: u16) -> u16 {
    let mut acc: u16 = 0;
    let mut j: usize = 0;
    while j < 16 {
        if (m >> j) & 1 == 1 {
            acc ^= cols[j];
        }
        j += 1;
    }
    acc
}

/// $\tilde{m} = \sum_j m_j v_j$ (GP §H.2): the field element of a 16-bit word.
///
/// Refines `JAM.Erasure.toField`.
pub fn to_field(m: u16) -> u16 {
    linear(&CANTOR, m)
}

/// The word whose field element is `x`: the inverse of [`to_field`].
///
/// Refines `JAM.Erasure.ofField`.
pub fn of_field(x: u16) -> u16 {
    linear(&CANTOR_INV, x)
}

/// The field element of an index: jam-lean's `toField` reads its argument modulo $2^{16}$.
fn to_field_index(i: usize) -> u16 {
    to_field((i % 65536) as u16)
}

/// The weight $w_s = 1 / \prod_{r \neq s} (x_s - x_r)$.
fn barycentric_weight(xs: &[u16], s: usize) -> u16 {
    let mut acc: u16 = 1;
    let mut r: usize = 0;
    while r < xs.len() {
        if r != s {
            acc = gf_mul(acc, gf_add(xs[s], xs[r]));
        }
        r += 1;
    }
    gf_inv(acc)
}

/// Lagrange weights: row $t$, column $s$ is $L_s(x_t)$, for the source points $x_s =
/// \widetilde{\mathbf{src}_s}$ and the target points $x_t = \widetilde{\mathbf{tgt}_t}$, in
/// barycentric form; a target equal to a source point (the first one, if several) gets the
/// indicator row.
///
/// Refines `JAM.Erasure.lagrange`.
pub fn lagrange(src: &[usize], tgt: &[usize]) -> Vec<Vec<u16>> {
    let mut xs: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < src.len() {
        xs.push(to_field_index(src[i]));
        i += 1;
    }
    let mut w: Vec<u16> = Vec::new();
    let mut s: usize = 0;
    while s < xs.len() {
        w.push(barycentric_weight(&xs, s));
        s += 1;
    }
    let mut out: Vec<Vec<u16>> = Vec::new();
    let mut t: usize = 0;
    while t < tgt.len() {
        let x = to_field_index(tgt[t]);
        // the first source point equal to x, if any
        let mut hit: usize = 0;
        while hit < xs.len() && xs[hit] != x {
            hit += 1;
        }
        let mut row: Vec<u16> = Vec::new();
        if hit < xs.len() {
            let mut r: usize = 0;
            while r < xs.len() {
                row.push(if r == hit { 1 } else { 0 });
                r += 1;
            }
        } else {
            let mut l: u16 = 1;
            let mut r: usize = 0;
            while r < xs.len() {
                l = gf_mul(l, gf_add(x, xs[r]));
                r += 1;
            }
            let mut s: usize = 0;
            while s < xs.len() {
                row.push(gf_mul(l, gf_mul(w[s], gf_inv(gf_add(x, xs[s])))));
                s += 1;
            }
        }
        out.push(row);
        t += 1;
    }
    out
}

/// Apply interpolation weights to words: the words at the target points, given the words at the
/// source points (a missing word reads as 0).
///
/// Refines `JAM.Erasure.interpolate`.
pub fn interpolate(m: &[Vec<u16>], words: &[u16]) -> Vec<u16> {
    let mut ys: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < words.len() {
        ys.push(to_field(words[i]));
        i += 1;
    }
    let mut out: Vec<u16> = Vec::new();
    let mut t: usize = 0;
    while t < m.len() {
        let row = &m[t];
        let mut acc: u16 = 0;
        let mut s: usize = 0;
        while s < row.len() {
            let y = if s < ys.len() { ys[s] } else { 0 };
            acc = gf_add(acc, gf_mul(row[s], y));
            s += 1;
        }
        out.push(of_field(acc));
        t += 1;
    }
    out
}

/// $\mathsf{W}_G$, the segment size in octets (GP Appendix I).
const SEGMENT_SIZE: usize = 4104;

/// $\fnecoriginalshards(v)$ (GP eq. `ecoriginalshards`): the largest $d < v/3 + 2$, $d > 0$, with
/// $\mathsf{W}_G \bmod 2d = 0$; 0 if there is none.
///
/// Refines `JAM.Erasure.originalShards`.
pub fn original_shards(v: usize) -> usize {
    let bound = v / 3 + 2;
    let mut best: usize = 0;
    // the candidates are visited in increasing order, so the last one found is the largest
    let mut d: usize = 1;
    while d < bound {
        // d ≤ v/3 + 1, so 2d cannot overflow
        if SEGMENT_SIZE % (2 * d) == 0 {
            best = d;
        }
        d += 1;
    }
    best
}

/// $d' = 2^{\lceil \log_2 d \rceil}$, the least power of two $\geq d$ (GP v0.8.1 §H.3), by the
/// same loop as jam-lean.
///
/// Refines `JAM.Erasure.paddedShards` for `d ≤ usize::MAX / 2`.
pub fn padded_shards(d: usize) -> usize {
    let mut n: usize = 1;
    let mut i: usize = 0;
    while i < d {
        if n < d {
            n *= 2;
        }
        i += 1;
    }
    n
}

/// $g(j)$, the code index whose word validator $j$ receives: $j$ for $j < d$, else
/// $j + (d' - d)$ (GP v0.8.1 §H.3).
///
/// Refines `JAM.Erasure.codeIndex` when the result fits a `usize`.
pub fn code_index(d: usize, j: usize) -> usize {
    if j < d {
        j
    } else {
        j + (padded_shards(d) - d)
    }
}

/// The word $\mathcal{E}_2^{-1}$ at octet offset `o` (missing octets read as 0).
fn word(b: &[u8], o: usize) -> u16 {
    let lo: u16 = if o < b.len() { b[o] as u16 } else { 0 };
    let hi: u16 = if o < b.len() && o + 1 < b.len() {
        b[o + 1] as u16
    } else {
        0
    };
    lo + 256 * hi
}

/// Append $\mathcal{E}_2(w)$.
fn push_word_octets(out: &mut Vec<u8>, w: u16) {
    out.push((w % 256) as u8);
    out.push((w / 256) as u8);
}

/// $\fnerasurecode{v}{k}$ (GP eq. `erasurecoding`, §H.3) with $d$ message words per piece and the
/// weights `m` from the $d'$ points $\mathbb{N}_{d'}$ to the code indices of the validators: the
/// data, of $2k \cdot d$ octets, is split into $d$ chunks of $k$ words; piece $p$ is word $p$ of
/// every chunk, followed by $d' - d$ zero words; each piece is coded into one word per validator;
/// chunk $i$ of the result is word $i$ of every piece. `None` if $d = 0$ or the length is not a
/// multiple of $2d$.
///
/// Refines `JAM.Erasure.encodeWith` for `d ≤ usize::MAX / 2`.
pub fn encode_with(d: usize, m: &[Vec<u16>], data: &[u8]) -> Option<Vec<Vec<u8>>> {
    if d == 0 || data.len() % (2 * d) != 0 {
        return None;
    }
    let k = data.len() / (2 * d);
    let n = padded_shards(d);
    let mut pieces: Vec<Vec<u16>> = Vec::new();
    let mut p: usize = 0;
    while p < k {
        let mut words: Vec<u16> = Vec::new();
        let mut j: usize = 0;
        while j < n {
            // 2kj + 2p < 2kd = |data|
            words.push(if j < d {
                word(data, 2 * k * j + 2 * p)
            } else {
                0
            });
            j += 1;
        }
        pieces.push(interpolate(m, &words));
        p += 1;
    }
    let mut chunks: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < m.len() {
        let mut chunk: Vec<u8> = Vec::new();
        let mut p: usize = 0;
        while p < k {
            let c = &pieces[p];
            push_word_octets(&mut chunk, if i < c.len() { c[i] } else { 0 });
            p += 1;
        }
        chunks.push(chunk);
        i += 1;
    }
    Some(chunks)
}

/// The weights $\mathcal{C}$ uses for $v$ validators: from $\mathbb{N}_{d'}$ to
/// $g(0), \ldots, g(v - 1)$.
///
/// Refines `JAM.Erasure.encodeWeights`.
pub fn encode_weights(v: usize) -> Vec<Vec<u16>> {
    let d = original_shards(v);
    let n = padded_shards(d);
    let mut src: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n {
        src.push(i);
        i += 1;
    }
    let mut tgt: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < v {
        tgt.push(code_index(d, j));
        j += 1;
    }
    lagrange(&src, &tgt)
}

/// $\fnerasurecode{v}{k}$ for $v$ validators (GP eq. `erasurecoding`).
///
/// Refines `JAM.Erasure.encode`.
pub fn encode(v: usize, data: &[u8]) -> Option<Vec<Vec<u8>>> {
    let m = encode_weights(v);
    encode_with(original_shards(v), &m, data)
}

/// Whether index `c[a].1` occurs again after position `a`.
fn repeated_later(c: &[(Vec<u8>, usize)], a: usize) -> bool {
    let mut b: usize = a + 1;
    while b < c.len() {
        if c[a].1 == c[b].1 {
            return true;
        }
        b += 1;
    }
    false
}

/// Whether the indices are pairwise distinct.
fn distinct(c: &[(Vec<u8>, usize)]) -> bool {
    let mut a: usize = 0;
    while a < c.len() {
        if repeated_later(c, a) {
            return false;
        }
        a += 1;
    }
    true
}

/// Whether every index is below `v` and every chunk has `len` octets.
fn all_below_and_of_length(c: &[(Vec<u8>, usize)], v: usize, len: usize) -> bool {
    let mut q: usize = 0;
    while q < c.len() {
        if c[q].1 >= v || c[q].0.len() != len {
            return false;
        }
        q += 1;
    }
    true
}

/// $\fnecrecover{v}{k}$ for $v$ validators (GP eq. `erasurecodinginv`): from
/// $d = \fnecoriginalshards(v)$ chunks of $2k$ octets with distinct validator indices below $v$,
/// the original $2k \cdot d$ octets. Piece $p$'s $d$ words, at the code indices $g(j)$, together
/// with the zeroes at $d, \ldots, d' - 1$, are interpolated back to the message points
/// $0 \ldots d-1$ and joined chunk by chunk. `None` if the chunks are not $d$ of equal even length
/// with distinct indices below $v$.
///
/// Refines `JAM.Erasure.recover`.
pub fn recover(v: usize, c: &[(Vec<u8>, usize)]) -> Option<Vec<u8>> {
    let d = original_shards(v);
    let n = padded_shards(d);
    if c.is_empty() {
        return None;
    }
    let len = c[0].0.len();
    if c.len() != d || !distinct(c) {
        return None;
    }
    if !all_below_and_of_length(c, v, len) || len % 2 != 0 {
        return None;
    }
    let k = len / 2;
    // source points: the code indices of the chunks, then the zero points d … d' − 1
    let mut src: Vec<usize> = Vec::new();
    let mut q: usize = 0;
    while q < c.len() {
        src.push(code_index(d, c[q].1));
        q += 1;
    }
    let mut z: usize = 0;
    while z < n - d {
        src.push(d + z);
        z += 1;
    }
    let mut tgt: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < d {
        tgt.push(j);
        j += 1;
    }
    let m = lagrange(&src, &tgt);
    let mut pieces: Vec<Vec<u16>> = Vec::new();
    let mut p: usize = 0;
    while p < k {
        let mut words: Vec<u16> = Vec::new();
        let mut q: usize = 0;
        while q < c.len() {
            words.push(word(&c[q].0, 2 * p));
            q += 1;
        }
        let mut z: usize = 0;
        while z < n - d {
            words.push(0);
            z += 1;
        }
        pieces.push(interpolate(&m, &words));
        p += 1;
    }
    // chunk j of the data is word j of every piece
    let mut out: Vec<u8> = Vec::new();
    let mut j: usize = 0;
    while j < d {
        let mut p: usize = 0;
        while p < k {
            let ws = &pieces[p];
            push_word_octets(&mut out, if j < ws.len() { ws[j] } else { 0 });
            p += 1;
        }
        j += 1;
    }
    Some(out)
}

#[cfg(test)]
mod tests;
