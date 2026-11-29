//! Program blobs (GP v0.8.1 §A.1 eq. `deblob`, jam-lean's `PVM.Program.deblob` and `PVM.Program.Blob.parse?`):
//! decoding a blob into $(\mathbf{c}, \mathbf{k}, \mathbf{j})$ and the validity checks $\mathfrak{v}_{\text{inst}}$ and
//! $\mathfrak{v}_{\text{blob}}$. Proved in `lean/Refines/JamPvm/Blob.lean`.
//!
//! **Duplicated code.** `encode_fixed`, `encode_nat`, `leading_ones`, `decode_le`, `eq_at`, `nat_value`
//! and `decode_nat` are copies of jam-codec's functions of the same names (proved there by
//! `Refines.JamCodec.decode_nat_spec` and the lemmas it uses), textually identical apart from these
//! comments. Charon and Aeneas extract one crate at a time, so a crate cannot yet call another's
//! proved code; the copies go once cross-crate extraction exists.

use crate::instr::format_of;
use crate::operands::{skip, zeta};
use crate::program::ProgramBuf;

/// $\mathsf{Z}_C = 2^{25}$, the most octets of instruction data (GP v0.8.1 eq. `deblob`).
pub const MAX_CODE_SIZE: u64 = 1 << 25;

/// $\mathsf{Z}_J = 2^{24}$, the most jump-table entries (GP v0.8.1 eq. `deblob`).
pub const MAX_JUMP_TABLE_ENTRIES: u64 = 1 << 24;

// ---- Copied from jam-codec (see the module comment). ----

pub fn encode_fixed(l: usize, x: u64, out: &mut Vec<u8>) {
    let mut v = x;
    let mut i = 0;
    while i < l {
        out.push((v & 0xff) as u8);
        v >>= 8;
        i += 1;
    }
}

pub fn encode_nat(x: u64, out: &mut Vec<u8>) {
    let mut l: usize = 0;
    while l < 8 && x >= (1u64 << (7 * (l + 1))) {
        l += 1;
    }
    if l == 8 {
        out.push(0xff);
        encode_fixed(8, x, out);
    } else {
        let prefix = (256u64 - (256u64 >> l)) + (x >> (8 * l));
        out.push(prefix as u8);
        encode_fixed(l, x & ((1u64 << (8 * l)) - 1), out);
    }
}

pub fn leading_ones(b: u8) -> usize {
    let mut l: usize = 0;
    while l < 8 && (b >> (7 - l)) & 1 == 1 {
        l += 1;
    }
    l
}

pub fn decode_le(bs: &[u8], pos: usize, n: usize) -> u64 {
    let mut x: u64 = 0;
    let mut i = n;
    while i > 0 {
        i -= 1;
        x = x * 256 + bs[pos + i] as u64;
    }
    x
}

fn eq_at(a: &[u8], bs: &[u8], pos: usize) -> bool {
    let mut i = 0;
    while i < a.len() {
        if a[i] != bs[pos + i] {
            return false;
        }
        i += 1;
    }
    true
}

fn nat_value(bs: &[u8], pos: usize, b: u8, l: usize) -> u64 {
    if l == 8 {
        decode_le(bs, pos + 1, 8)
    } else {
        (b as u64 - (256 - (256u64 >> l))) * (1u64 << (8 * l)) + decode_le(bs, pos + 1, l)
    }
}

pub fn decode_nat(bs: &[u8], pos: usize) -> Option<(u64, usize)> {
    if pos >= bs.len() {
        return None;
    }
    let b = bs[pos];
    let l = leading_ones(b);
    let n = if l == 8 { 8 } else { l };
    if bs.len() - pos - 1 < n {
        return None;
    }
    let x = nat_value(bs, pos, b, l);
    let mut enc = Vec::new();
    encode_nat(x, &mut enc);
    // Either check alone rejects exactly the non-canonical inputs (docs/jam-codec.md, Mutation
    // testing); both are kept, as written in the paper's terms: re-encode and compare.
    if enc.len() != n + 1 || !eq_at(&enc, bs, pos) {
        return None;
    }
    Some((x, pos + 1 + n))
}

// ---- Blobs. ----

/// The unique $(\mathbf{c}, \mathbf{k}, \mathbf{j})$ with
/// $p = \mathcal{E}(|\mathbf{j}|) \frown \mathcal{E}_1(z) \frown \mathcal{E}(|\mathbf{c}|) \frown \mathcal{E}_z(\mathbf{j}) \frown \mathcal{E}(\mathbf{c}) \frown \mathcal{E}(\mathbf{k})$,
/// $z \le 4$, $|\mathbf{j}| \le \mathsf{Z}_J$, $|\mathbf{c}| \le \mathsf{Z}_C$ and $|\mathbf{k}| = |\mathbf{c}|$, the bitmask packed least-significant bit
/// first in exactly $\lceil |\mathbf{c}| / 8 \rceil$ octets with zero padding.
///
/// Refines `PVM.Program.Blob.parse? p`.
pub fn parse(p: &[u8]) -> Option<ProgramBuf> {
    let (j_len, pos) = match decode_nat(p, 0) {
        Some(r) => r,
        None => return None,
    };
    if j_len > MAX_JUMP_TABLE_ENTRIES {
        return None;
    }
    if pos >= p.len() {
        return None;
    }
    let z = p[pos] as usize;
    if z > 4 {
        return None;
    }
    let pos = pos + 1;
    let (c_len, pos) = match decode_nat(p, pos) {
        Some(r) => r,
        None => return None,
    };
    if c_len > MAX_CODE_SIZE {
        return None;
    }
    let j_len = j_len as usize;
    let c_len = c_len as usize;
    if p.len() - pos < j_len * z {
        return None;
    }
    let mut jump_table: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < j_len {
        jump_table.push(decode_le(p, pos + i * z, z) as u32);
        i += 1;
    }
    let pos = pos + j_len * z;
    if p.len() - pos < c_len {
        return None;
    }
    let mut code: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < c_len {
        code.push(p[pos + i]);
        i += 1;
    }
    let pos = pos + c_len;
    let rest = p.len() - pos;
    if rest != (c_len + 7) / 8 {
        return None;
    }
    let mut mask: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < c_len {
        mask.push((p[pos + i / 8] >> (i % 8)) & 1 == 1);
        i += 1;
    }
    while i < 8 * rest {
        if (p[pos + i / 8] >> (i % 8)) & 1 == 1 {
            return None;
        }
        i += 1;
    }
    Some(ProgramBuf { code, mask, jump_table })
}

/// $n \in T$, the opcodes that terminate a basic block (GP §A.3).
///
/// Refines `PVM.isTerminator n`.
pub fn is_terminator(n: u8) -> bool {
    match n {
        0 | 1 | 40 | 50 | 80 | 180 | 170 | 171 | 172 | 173 | 174 | 175 => true,
        81..=90 => true,
        _ => false,
    }
}

/// $\mathfrak{v}_{\text{inst}}(\mathbf{c}, \mathbf{k}, \imath) = |\mathbf{k}| = |\mathbf{c}| \wedge \imath < |\mathbf{k}| \wedge \mathbf{k}_\imath = 1 \wedge \mathbf{c}_\imath \in U$ (GP §A.1).
///
/// Refines `PVM.Program.vInst P i` for `P` with these $\mathbf{c}$ and $\mathbf{k}$.
pub fn v_inst(code: &[u8], mask: &[bool], i: usize) -> bool {
    if mask.len() != code.len() {
        return false;
    }
    if i >= mask.len() {
        return false;
    }
    if !mask[i] {
        return false;
    }
    match format_of(zeta(code, i, 0)) {
        Some(_) => true,
        None => false,
    }
}

/// $\mathfrak{v}_{\text{blob}}(\mathbf{c}, \mathbf{k}, 0)$ (GP §A.1): walking the instructions from 0, each is valid,
/// and the walk ends exactly at $|\mathbf{k}|$ after a block terminator.
///
/// Refines `PVM.Program.vBlob P` for `P` with these $\mathbf{c}$ and $\mathbf{k}$.
pub fn v_blob(code: &[u8], mask: &[bool]) -> bool {
    let mut i: usize = 0;
    loop {
        if i > 0 && i == mask.len() {
            return true;
        }
        let nx = i + 1 + skip(mask, i);
        if nx == mask.len() && !is_terminator(zeta(code, i, 0)) {
            return false;
        }
        if !v_inst(code, mask, i) {
            return false;
        }
        i = nx;
    }
}

/// $\text{deblob}(p, \imath)$ (GP v0.8.1 eq. `deblob`): the program if `p` decodes, $\mathfrak{v}_{\text{blob}}$ holds and
/// $\mathfrak{v}_{\text{inst}}$ holds at $\imath$; otherwise $\nabla$ (`None`).
///
/// Refines `PVM.Program.deblob p i`.
pub fn deblob(p: &[u8], i: usize) -> Option<ProgramBuf> {
    match parse(p) {
        None => None,
        Some(b) => {
            if v_blob(&b.code, &b.mask) && v_inst(&b.code, &b.mask, i) {
                Some(b)
            } else {
                None
            }
        }
    }
}
