//! Ring VRF verification (GP v0.8.1 Appendix G, the VRF spec's Draft 35 §5), as jam-lean's
//! `JamCrypto.Ring.verify081 srs (keysetSize 2048) root ctx msg proof .vectors`: the 784-octet proof
//! is the output point $O$ (32 octets), a Pedersen VRF proof (160) and a ring proof (592);
//! verification is Pedersen verification for $(I, O) = (\text{hash\_to\_curve}(c), O)$ and additional
//! data $m$, then the ring proof (w3f ring-proof) for the key commitment $\bar{Y}$: the
//! Fiat–Shamir transcript (SHAKE128, `Ring.Transcript`), the seven PIOP constraints at $\zeta$ and
//! the two KZG openings in one pairing product.
//!
//! SHA-512 and SHAKE128 are parameters (`jam_crypto_field::Sha512`, [`Shake128`]).

use crate::curve::{self, Aff};
use crate::ntt;
use crate::root;
use crate::srs::Srs;
use jam_bandersnatch::{codec, h2c, pedersen};
use jam_bls12381::{g1, pairing};
use jam_crypto_field::fr::{self, Fr};
use jam_crypto_field::Sha512;

/// The SHAKE128 extendable-output function, as a parameter.
pub trait Shake128 {
    /// The first `n` octets of SHAKE128 of `m`.
    fn shake128(m: &[u8], n: usize) -> Vec<u8>;
}

/// The ring proof's Fiat–Shamir transcript (jam-lean `Ring.Transcript`): every octet written to the
/// SHAKE128 stream, and the length of the current, not yet separated, write.
pub struct Transcript {
    pub buf: Vec<u8>,
    pub open: bool,
    pub len: usize,
}

fn push_all(v: &mut Vec<u8>, s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        v.push(s[i]);
        i += 1;
    }
}

/// Closes the current write with its length, 4 octets big endian (jam-lean `Transcript.separate`).
pub fn separate(t: &mut Transcript) {
    if t.open {
        let l = t.len;
        t.buf.push(((l >> 24) % 256) as u8);
        t.buf.push(((l >> 16) % 256) as u8);
        t.buf.push(((l >> 8) % 256) as u8);
        t.buf.push((l % 256) as u8);
        t.open = false;
        t.len = 0;
    }
}

/// Writes octets (jam-lean `Transcript.write`).
pub fn write(t: &mut Transcript, bs: &[u8]) {
    push_all(&mut t.buf, bs);
    let l = if t.open { t.len } else { 0 };
    t.open = true;
    t.len = l + bs.len();
}

/// A label, or an appended item (jam-lean `Transcript.label`, `Transcript.append`).
pub fn label(t: &mut Transcript, l: &[u8]) {
    separate(t);
    write(t, l);
    separate(t);
}

/// The transcript with the initial label (jam-lean `Transcript.new`).
pub fn new_transcript(l: &[u8]) -> Transcript {
    let mut t = Transcript { buf: Vec::new(), open: false, len: 0 };
    label(&mut t, l);
    t
}

/// `"challenge"`.
pub const CHALLENGE: [u8; 9] = [99, 104, 97, 108, 108, 101, 110, 103, 101];

/// $n$ octets of the XOF for a label, and the transcript after it (jam-lean `Transcript.challenge`).
pub fn challenge<K: Shake128>(t: &mut Transcript, l: &[u8], n: usize) -> Vec<u8> {
    label(t, l);
    write(t, &CHALLENGE);
    let out = K::shake128(&t.buf, n);
    separate(t);
    out
}

/// A challenge in $\mathbb{F}_r$: 48 XOF octets, big endian, reduced (jam-lean `Ring.frChallenge`).
pub fn fr_challenge<K: Shake128>(t: &mut Transcript, l: &[u8]) -> Fr {
    let bs = challenge::<K>(t, l, 48);
    h2c::field_from_be48(&bs, 0)
}

/// `n` challenges for the same label (jam-lean `Ring.frChallenges`).
pub fn fr_challenges<K: Shake128>(t: &mut Transcript, l: &[u8], n: usize) -> Vec<Fr> {
    let mut out: Vec<Fr> = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(fr_challenge::<K>(t, l));
        i += 1;
    }
    out
}

/// The ring proof (w3f ring-proof `RingProof`, in serialization order; jam-lean `Ring.RingProof`).
pub struct RingProof {
    pub c_bits: g1::Aff,
    pub c_ipa: g1::Aff,
    pub c_ax: g1::Aff,
    pub c_ay: g1::Aff,
    pub evals: Vec<Fr>,
    pub c_quot: g1::Aff,
    pub lin: Fr,
    pub p_zeta: g1::Aff,
    pub p_zeta_omega: g1::Aff,
}

/// The G1 point compressed at `bs[off..off + 48]`.
fn g1_at(bs: &[u8], off: usize) -> Option<g1::Aff> {
    let mut b: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < 48 {
        b.push(bs[off + i]);
        i += 1;
    }
    g1::decompress(&b)
}

/// An element of $\mathbb{F}_r$: 32 octets little endian, below $r$ (jam-lean `Ring.decodeFr`).
fn fr_at(bs: &[u8], off: usize) -> Option<Fr> {
    fr::from_le_checked(bs, off)
}

/// The 592-octet ring proof (jam-lean `Ring.decodeRingProof`).
pub fn decode_ring_proof(bs: &[u8]) -> Option<RingProof> {
    if bs.len() != 592 {
        return None;
    }
    let c_bits = match g1_at(bs, 0) { Some(p) => p, None => return None };
    let c_ipa = match g1_at(bs, 48) { Some(p) => p, None => return None };
    let c_ax = match g1_at(bs, 96) { Some(p) => p, None => return None };
    let c_ay = match g1_at(bs, 144) { Some(p) => p, None => return None };
    let mut evals: Vec<Fr> = Vec::new();
    let mut okv = true;
    let mut k = 0;
    while k < 7 && okv {
        match fr_at(bs, 192 + 32 * k) {
            Some(e) => evals.push(e),
            None => okv = false,
        }
        k += 1;
    }
    if !okv {
        return None;
    }
    let c_quot = match g1_at(bs, 416) { Some(p) => p, None => return None };
    let lin = match fr_at(bs, 464) { Some(e) => e, None => return None };
    let p_zeta = match g1_at(bs, 496) { Some(p) => p, None => return None };
    let p_zeta_omega = match g1_at(bs, 544) { Some(p) => p, None => return None };
    Some(RingProof { c_bits, c_ipa, c_ax, c_ay, evals, c_quot, lin, p_zeta, p_zeta_omega })
}

/// $\sum_i k_i \cdot P_i$ (jam-lean `Ring.combine`).
fn combine(pts: &[g1::Aff], ks: &[Fr]) -> g1::Jac {
    let n = if pts.len() < ks.len() { pts.len() } else { ks.len() };
    let mut acc = g1::jac_zero();
    let mut i = 0;
    while i < n {
        acc = g1::add_j(&acc, &g1::smul(&g1::aff_to_jac(&pts[i]), &fr::to_int(&ks[i])));
        i += 1;
    }
    acc
}

/// `"vk"`, `"instance"`, … : the transcript labels of the ring proof.
const L_VK: [u8; 2] = [118, 107];
const L_INSTANCE: [u8; 8] = [105, 110, 115, 116, 97, 110, 99, 101];
const L_COMMITTED: [u8; 14] = [99, 111, 109, 109, 105, 116, 116, 101, 100, 95, 99, 111, 108, 115];
const L_AGG: [u8; 23] = [99, 111, 110, 115, 116, 114, 97, 105, 110, 116, 115, 95, 97, 103, 103, 114, 101, 103, 97, 116, 105, 111, 110];
const L_QUOT: [u8; 8] = [113, 117, 111, 116, 105, 101, 110, 116];
const L_EVAL_POINT: [u8; 16] = [101, 118, 97, 108, 117, 97, 116, 105, 111, 110, 95, 112, 111, 105, 110, 116];
const L_REG_EVALS: [u8; 20] = [114, 101, 103, 105, 115, 116, 101, 114, 95, 101, 118, 97, 108, 117, 97, 116, 105, 111, 110, 115];
const L_SHIFTED: [u8; 32] = [115, 104, 105, 102, 116, 101, 100, 95, 108, 105, 110, 101, 97, 114, 105, 122, 97, 116, 105, 111, 110, 95, 101, 118, 97, 108, 117, 97, 116, 105, 111, 110];
const L_KZG_AGG: [u8; 15] = [107, 122, 103, 95, 97, 103, 103, 114, 101, 103, 97, 116, 105, 111, 110];
const L_KZG_ZETA: [u8; 14] = [107, 122, 103, 95, 112, 114, 111, 111, 102, 95, 122, 101, 116, 97];
const L_KZG_ZETA_OMEGA: [u8; 20] = [107, 122, 103, 95, 112, 114, 111, 111, 102, 95, 122, 101, 116, 97, 95, 111, 109, 101, 103, 97];
const L_RNG: [u8; 14] = [116, 114, 97, 110, 115, 99, 114, 105, 112, 116, 95, 114, 110, 103];
/// `"Bandersnatch-SHA512-ELL2-v1"`: the transcript label of `Consts.v081 .vectors`.
pub const SUITE_LABEL: [u8; 27] = [66, 97, 110, 100, 101, 114, 115, 110, 97, 116, 99, 104, 45, 83, 72, 65, 53, 49, 50, 45, 69, 76, 76, 50, 45, 118, 49];

/// `n` octets of `bs` from `off` (requires `off + n <= bs.len()`).
fn sub(bs: &[u8], off: usize, n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < n {
        v.push(bs[off + i]);
        i += 1;
    }
    v
}

/// The 32 octets of `bs` from `off` (requires `off + 32 <= bs.len()`).
fn arr32(bs: &[u8], off: usize) -> [u8; 32] {
    let mut a = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        a[i] = bs[off + i];
        i += 1;
    }
    a
}

/// Appends the 32-octet little-endian encodings of `xs`.
fn push_frs(v: &mut Vec<u8>, xs: &[Fr]) {
    let mut i = 0;
    while i < xs.len() {
        push_all(v, &fr::to_le(&xs[i]));
        i += 1;
    }
}

/// $\sum_i a_i b_i$ over the shorter of the two.
fn dot(a: &[Fr], b: &[Fr]) -> Fr {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut acc = fr::zero();
    let mut i = 0;
    while i < n {
        acc = fr::add(&acc, &fr::mul(&a[i], &b[i]));
        i += 1;
    }
    acc
}

/// The transcript's challenges of a ring proof (jam-lean `Ring.ringProofOk`, the transcript
/// part): the constraint weights $\alpha$ (7), $\zeta$, the opening weights $\nu$ (8), and the
/// 16-octet random weight as an integer.
pub fn ring_challenges<K: Shake128>(
    sr: &Srs,
    label_: &[u8],
    cx: &g1::Aff,
    cy: &g1::Aff,
    csel: &g1::Aff,
    result: &Aff,
    p: &RingProof,
) -> (Vec<Fr>, Fr, Vec<Fr>, [u64; 4]) {
    let mut vk: Vec<u8> = Vec::new();
    push_all(&mut vk, &g1::encode_uncompressed(&sr.g1[0]));
    push_all(&mut vk, &sr.g2[0]);
    push_all(&mut vk, &sr.g2[1]);
    push_all(&mut vk, &g1::encode_uncompressed(cx));
    push_all(&mut vk, &g1::encode_uncompressed(cy));
    push_all(&mut vk, &g1::encode_uncompressed(csel));
    let mut t = new_transcript(label_);
    label(&mut t, &L_VK);
    label(&mut t, &vk);
    label(&mut t, &L_INSTANCE);
    let mut inst: Vec<u8> = Vec::new();
    push_all(&mut inst, &fr::to_le(&result.x));
    push_all(&mut inst, &fr::to_le(&result.y));
    label(&mut t, &inst);
    label(&mut t, &L_COMMITTED);
    let mut cc: Vec<u8> = Vec::new();
    push_all(&mut cc, &g1::encode_uncompressed(&p.c_bits));
    push_all(&mut cc, &g1::encode_uncompressed(&p.c_ipa));
    push_all(&mut cc, &g1::encode_uncompressed(&p.c_ax));
    push_all(&mut cc, &g1::encode_uncompressed(&p.c_ay));
    label(&mut t, &cc);
    let alphas = fr_challenges::<K>(&mut t, &L_AGG, 7);
    label(&mut t, &L_QUOT);
    label(&mut t, &g1::encode_uncompressed(&p.c_quot));
    let zeta = fr_challenge::<K>(&mut t, &L_EVAL_POINT);
    label(&mut t, &L_REG_EVALS);
    let mut ev: Vec<u8> = Vec::new();
    push_frs(&mut ev, &p.evals);
    label(&mut t, &ev);
    label(&mut t, &L_SHIFTED);
    label(&mut t, &fr::to_le(&p.lin));
    let nus = fr_challenges::<K>(&mut t, &L_KZG_AGG, 8);
    label(&mut t, &L_KZG_ZETA);
    label(&mut t, &g1::encode_uncompressed(&p.p_zeta));
    label(&mut t, &L_KZG_ZETA_OMEGA);
    label(&mut t, &g1::encode_uncompressed(&p.p_zeta_omega));
    let rbs = challenge::<K>(&mut t, &L_RNG, 16);
    (alphas, zeta, nus, [crate::srs::u64_le(&rbs, 0), crate::srs::u64_le(&rbs, 8), 0, 0])
}

/// The domain evaluated at $\zeta$ (3 zero-knowledge rows): $\omega$, the "not last" factor, the
/// inverse vanishing polynomial, and the first and last Lagrange polynomials (jam-lean
/// `Ring.ringProofOk`; `Spec.RingVerify.domainAt`). Requires `0 < dom`.
pub fn domain_at(dom: usize, zeta: &Fr) -> (Fr, Fr, Fr, Fr, Fr) {
    let one = fr::one();
    let om = ntt::omega(dom);
    let om_inv = fr::inv_euclid(&om);
    let zn1 = fr::sub(&ntt::pow_u64(zeta, dom as u64), &one);
    let prod = fr::mul(
        &fr::mul(&fr::sub(zeta, &om_inv), &fr::sub(zeta, &ntt::pow_u64(&om_inv, 2))),
        &fr::sub(zeta, &ntt::pow_u64(&om_inv, 3)),
    );
    let not_last = fr::sub(zeta, &ntt::pow_u64(&om_inv, 4));
    let van_inv = fr::mul(&prod, &fr::inv_euclid(&zn1));
    let zn_n = fr::mul(&zn1, &fr::inv_euclid(&ntt::of_usize(dom)));
    let l_first = fr::mul(&zn_n, &fr::inv_euclid(&fr::sub(zeta, &one)));
    let l_last = fr::mul(&zn_n, &fr::inv_euclid(&fr::sub(&fr::mul(&ntt::pow_u64(&om, 4), zeta), &one)));
    (om, not_last, van_inv, l_first, l_last)
}

/// The seven PIOP constraints at $\zeta$ (`Spec.RingVerify.constraintsAt`). Requires
/// `e.len() == 7`.
pub fn constraints_at(seed: &Aff, result: &Aff, e: &[Fr], not_last: &Fr, l_first: &Fr, l_last: &Fr) -> Vec<Fr> {
    let one = fr::one();
    let (px, py, sel, b, ipa, ax, ay) = (e[0], e[1], e[2], e[3], e[4], e[5], e[6]);
    let sr = curve::to_aff(&curve::add_e(&curve::to_ext(seed), &curve::to_ext(result)));
    let nb = fr::sub(&one, &b);
    let axay = fr::mul(&ax, &ay);
    let pxpy = fr::mul(&px, &py);
    let c0 = fr::mul(&fr::sub(&fr::neg(&ipa), &fr::mul(&sel, &b)), not_last);
    let c1 = fr::mul(&fr::sub(&fr::neg(&fr::mul(&b, &fr::add(&axay, &pxpy))), &fr::mul(&nb, &ax)), not_last);
    let c2 = fr::mul(&fr::sub(&fr::neg(&fr::mul(&b, &fr::sub(&axay, &pxpy))), &fr::mul(&nb, &ay)), not_last);
    let c3 = fr::mul(&b, &nb);
    let c4 = fr::add(&fr::mul(&fr::sub(&ax, &seed.x), l_first), &fr::mul(&fr::sub(&ax, &sr.x), l_last));
    let c5 = fr::add(&fr::mul(&fr::sub(&ay, &seed.y), l_first), &fr::mul(&fr::sub(&ay, &sr.y), l_last));
    let c6 = fr::add(&fr::mul(&ipa, l_first), &fr::mul(&fr::sub(&ipa, &one), l_last));
    vec![c0, c1, c2, c3, c4, c5, c6]
}

/// The scalars of the linearization commitment (`Spec.RingVerify.linScalars`). Requires
/// `alphas.len() >= 3` and `e.len() == 7`.
pub fn lin_scalars(alphas: &[Fr], e: &[Fr], not_last: &Fr) -> Vec<Fr> {
    let (px, py, b, ax, ay) = (e[0], e[1], e[3], e[5], e[6]);
    let nb = fr::sub(&fr::one(), &b);
    let c_acc_x1 = fr::mul(
        &fr::add(&fr::mul(&b, &fr::add(&fr::mul(&ay, &py), &fr::mul(&curve::a(), &fr::mul(&ax, &px)))), &nb),
        not_last,
    );
    let c_acc_y2 = fr::mul(&fr::add(&fr::mul(&b, &fr::sub(&fr::mul(&ax, &py), &fr::mul(&px, &ay))), &nb), not_last);
    vec![fr::mul(&alphas[0], not_last), fr::mul(&alphas[1], &c_acc_x1), fr::mul(&alphas[2], &c_acc_y2)]
}

/// The KZG check of the two openings, at $\zeta$ (aggregated commitment `cl`, value `agg_y`) and
/// at $\zeta\omega$ (linearization commitment `lin`): $e(\sum_i r_i(y_i G - x_i \pi_i - C_i), G_2)
/// \cdot e(\sum_i r_i \pi_i, \tau G_2) = 1$ with $r = (1, \mathit{rnd})$ (`Spec.RingVerify.kzgOk`).
#[allow(clippy::too_many_arguments)]
pub fn kzg_ok(
    g: &g1::Aff,
    g2: &pairing::G2,
    tg2: &pairing::G2,
    cl: &g1::Jac,
    lin: &g1::Jac,
    p: &RingProof,
    zeta: &Fr,
    zeta_omega: &Fr,
    agg_y: &Fr,
    rnd: &[u64; 4],
) -> bool {
    let rnd_fr = fr::from_int(rnd);
    let pz = g1::aff_to_jac(&p.p_zeta);
    let pzo = g1::aff_to_jac(&p.p_zeta_omega);
    let acc_a = g1::add_j(
        &g1::smul(&g1::aff_to_jac(g), &fr::to_int(&fr::add(agg_y, &fr::mul(&rnd_fr, &p.lin)))),
        &g1::neg_j(&g1::add_j(
            &g1::add_j(&g1::smul(&pz, &fr::to_int(zeta)), cl),
            &g1::smul(&g1::add_j(&g1::smul(&pzo, &fr::to_int(zeta_omega)), lin), rnd),
        )),
    );
    let acc_p = g1::add_j(&pz, &g1::smul(&pzo, rnd));
    let pairs: Vec<(g1::Aff, pairing::G2)> = vec![(g1::to_aff(&acc_a), *g2), (g1::to_aff(&acc_p), *tg2)];
    pairing::pairing_check(&pairs)
}

/// The ring proof verifier (jam-lean `Ring.ringProofOk srs dom cx cy csel result p k` with
/// `k.label = label_`, `k.seed = seed`): the ring with commitment $(cx, cy, csel)$ over the domain
/// of size `dom` holds a key $k$ with $k + b \cdot H$ = `result` for some $b$. Requires
/// `p.evals.len() == 7` (as [`decode_ring_proof`] gives) and `0 < dom`.
#[allow(clippy::too_many_arguments)]
pub fn ring_proof_ok<K: Shake128>(
    srs: &Srs,
    dom: usize,
    label_: &[u8],
    seed: &Aff,
    cx: &g1::Aff,
    cy: &g1::Aff,
    csel: &g1::Aff,
    result: &Aff,
    p: &RingProof,
) -> bool {
    if srs.g2.len() < 2 || srs.g1.is_empty() {
        return false;
    }
    let g2 = match pairing::g2_decode(&srs.g2[0]) { Some(q) => q, None => return false };
    let tg2 = match pairing::g2_decode(&srs.g2[1]) { Some(q) => q, None => return false };
    let (alphas, zeta, nus, rnd) = ring_challenges::<K>(srs, label_, cx, cy, csel, result, p);
    let (om, not_last, van_inv, l_first, l_last) = domain_at(dom, &zeta);
    let cs = constraints_at(seed, result, &p.evals, &not_last, &l_first, &l_last);
    let q_zeta = fr::mul(&fr::add(&dot(&alphas, &cs), &p.lin), &van_inv);
    let cols: Vec<g1::Aff> = vec![*cx, *cy, *csel, p.c_bits, p.c_ipa, p.c_ax, p.c_ay, p.c_quot];
    let mut ys: Vec<Fr> = Vec::new();
    let mut i = 0;
    while i < p.evals.len() {
        ys.push(p.evals[i]);
        i += 1;
    }
    ys.push(q_zeta);
    let cl = combine(&cols, &nus);
    let lin = combine(&[p.c_ipa, p.c_ax, p.c_ay], &lin_scalars(&alphas, &p.evals, &not_last));
    kzg_ok(&srs.g1[0], &g2, &tg2, &cl, &lin, p, &zeta, &fr::mul(&zeta, &om), &dot(&nus, &ys), &rnd)
}

/// $x \in \bsringproofbase{}_r^{m}\langle c\rangle$ (GP v0.8.1) for rings of up to `ring_size`
/// keys (jam-lean `Ring.verify081 srs ringSize root ctx msg proof .vectors`).
pub fn verify081<H: Sha512, K: Shake128>(
    srs: &Srs,
    ring_size: usize,
    root_: &[u8],
    ctx: &[u8],
    msg: &[u8],
    proof: &[u8],
) -> bool {
    if root_.len() != 144 || proof.len() != 784 {
        return false;
    }
    let cx = match g1::decompress(&sub(root_, 0, 48)) { Some(p) => p, None => return false };
    let cy = match g1::decompress(&sub(root_, 48, 48)) { Some(p) => p, None => return false };
    let csel = match g1::decompress(&sub(root_, 96, 48)) { Some(p) => p, None => return false };
    let output = match codec::decode_at(proof, 0) { Some(p) => p, None => return false };
    let (pk, r, ok, s, sb) = match pedersen::proof_decode(&sub(proof, 32, 160)) {
        Some(x) => x,
        None => return false,
    };
    let rp = match decode_ring_proof(&sub(proof, 192, 592)) { Some(x) => x, None => return false };
    let input = match h2c::hash_to_curve::<H>(ctx) { Some(p) => p, None => return false };
    if !pedersen::verify::<H>(&input, &output, msg, &pk, &r, &ok, &s, &sb) {
        return false;
    }
    // The same octets decoded as Pedersen's pk_com above (on the curve, in the prime subgroup), so
    // this decode cannot fail; it reads them into the ring code's curve type, as jam-lean does.
    let pk_com = match curve::decode(&arr32(proof, 32)) { Some(p) => p, None => return false };
    let dom = root::domain_size(ring_size);
    if srs.g1.len() < dom {
        return false;
    }
    ring_proof_ok::<K>(srs, dom, &SUITE_LABEL, &curve::accumulator_base(), &cx, &cy, &csel, &pk_com, &rp)
}

/// Ring VRF verification for JAM's rings (GP v0.8.1, $V$ = the ring size of the domain 2048).
pub fn verify<H: Sha512, K: Shake128>(srs: &Srs, root_: &[u8], ctx: &[u8], msg: &[u8], proof: &[u8]) -> bool {
    verify081::<H, K>(srs, root::keyset_size(2048), root_, ctx, msg, proof)
}
