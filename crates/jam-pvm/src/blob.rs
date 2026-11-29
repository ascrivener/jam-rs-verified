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
use crate::memory::{Access, Memory};
use crate::program::{ProgramBuf, Regs};
use crate::terminator::is_terminator;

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

// ---- Standard program initialisation Y (GP v0.8.1 §A.7). ----

/// $\mathsf{Z}_Z = 2^{16}$, the major zone size (GP v0.8.1 eq. `jamblobformat`).
pub const ZONE_SIZE: u64 = 65536;

/// $\mathsf{Z}_I = 2^{24}$, the most argument octets (GP v0.8.1 eq. `jamblobformat`).
pub const INPUT_SIZE: u64 = 16777216;

/// $2^{32}$.
const TWO32: u64 = 4294967296;

/// A standard JAM program blob's parts (GP v0.8.1 eq. `jamblobformat`): read-only data $\mathbf{o}$,
/// read-write data $\mathbf{w}$, `heap_pages` ($z$, from $\mathcal{E}_2$), `stack_size` ($s$, from $\mathcal{E}_3$) and the PVM
/// blob $\mathbf{p}$.
///
/// Mirrors `PVM.JamBlob` (`Bridge.Pvm.jamBlob`).
pub struct JamBlob {
    pub ro: Vec<u8>,
    pub rw: Vec<u8>,
    pub heap_pages: u16,
    pub stack_size: u32,
    pub code: Vec<u8>,
}

/// The `n` octets of `b` from `pos` (the caller ensures they are in bounds).
fn copy_range(b: &[u8], pos: usize, n: usize) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < n {
        v.push(b[pos + i]);
        i += 1;
    }
    v
}

/// The unique $(\mathbf{o}, \mathbf{w}, z, s, \mathbf{p})$ with
/// $\mathcal{E}_3(|\mathbf{o}|) \frown \mathcal{E}_3(|\mathbf{w}|) \frown \mathcal{E}_2(z) \frown \mathcal{E}_3(s) \frown \mathbf{o} \frown \mathbf{w} \frown \mathcal{E}_4(|\mathbf{p}|) \frown \mathbf{p}$
/// equal to the octets of `b` from `base`.
///
/// Refines `PVM.JamBlob.parse?` of those octets.
pub fn parse_jam_blob(b: &[u8], base: usize) -> Option<JamBlob> {
    if base > b.len() || b.len() - base < 11 {
        return None;
    }
    let o_len = decode_le(b, base, 3) as usize;
    let w_len = decode_le(b, base + 3, 3) as usize;
    let z = decode_le(b, base + 6, 2) as u16;
    let s = decode_le(b, base + 8, 3) as u32;
    let pos = base + 11;
    if b.len() - pos < o_len {
        return None;
    }
    let ro = copy_range(b, pos, o_len);
    let pos = pos + o_len;
    if b.len() - pos < w_len {
        return None;
    }
    let rw = copy_range(b, pos, w_len);
    let pos = pos + w_len;
    if b.len() - pos < 4 {
        return None;
    }
    let p_len = decode_le(b, pos, 4) as usize;
    let pos = pos + 4;
    if b.len() - pos != p_len {
        return None;
    }
    let code = copy_range(b, pos, p_len);
    Some(JamBlob { ro, rw, heap_pages: z, stack_size: s, code })
}

/// The blob without its metadata $\mathcal{E}(\updownarrow\mathbf{m})$ (GP v0.8.1 eq. `jamblobformat`), parsed.
///
/// Refines `PVM.JamBlob.parseStd? b`.
pub fn parse_std(b: &[u8]) -> Option<JamBlob> {
    let (m_len, pos) = match decode_nat(b, 0) {
        Some(r) => r,
        None => return None,
    };
    if ((b.len() - pos) as u64) < m_len {
        return None;
    }
    parse_jam_blob(b, pos + m_len as usize)
}

/// $P(x) = \mathsf{Z}_P \lceil x / \mathsf{Z}_P \rceil$.
fn round_page(x: u64) -> u64 {
    4096 * ((x + 4095) / 4096)
}

/// $Z(x) = \mathsf{Z}_Z \lceil x / \mathsf{Z}_Z \rceil$.
fn round_zone(x: u64) -> u64 {
    ZONE_SIZE * ((x + ZONE_SIZE - 1) / ZONE_SIZE)
}

/// Sets pages `first, …, first + count − 1` to `acc`, in ascending order.
fn set_pages(m: &mut Memory, first: u32, count: u32, acc: Access) {
    let mut k: u32 = 0;
    while k < count {
        m.set_page(first + k, acc);
        k += 1;
    }
}

/// Writes `bs` at `a, a + 1, …` (addresses wrap modulo $2^{32}$).
fn write_bytes(m: &mut Memory, a: u32, bs: &[u8]) {
    let mut k: usize = 0;
    while k < bs.len() {
        m.write(a.wrapping_add(k as u32), bs[k]);
        k += 1;
    }
}

/// $Y(\mathbf{p}, \mathbf{a})$ (GP v0.8.1 §A.7): the PVM blob, the registers and the RAM for the standard program
/// blob `b` and arguments `a`, or `None` if `b` does not decode, the sections do not fit in $2^{32}$, or
/// `a` is longer than $\mathsf{Z}_I$. The RAM is built as jam-lean builds it: page modes for the read-only,
/// read-write (with heap), stack and argument sections, then the three data sections written.
///
/// Refines `PVM.standardInit b a`.
pub fn standard_init(b: &[u8], a: &[u8]) -> Option<(Vec<u8>, Regs, Memory)> {
    if (a.len() as u64) > INPUT_SIZE {
        return None;
    }
    let jb = match parse_std(b) {
        Some(jb) => jb,
        None => return None,
    };
    let ro = jb.ro.len() as u64;
    let rw = jb.rw.len() as u64;
    let z = jb.heap_pages as u64;
    let s = jb.stack_size as u64;
    if 5 * ZONE_SIZE + round_zone(ro) + round_zone(rw + z * 4096) + round_zone(s) + INPUT_SIZE > TWO32 {
        return None;
    }
    let rw_start = 2 * ZONE_SIZE + round_zone(ro);
    let stack_end = TWO32 - 2 * ZONE_SIZE - INPUT_SIZE;
    let arg_start = TWO32 - ZONE_SIZE - INPUT_SIZE;
    let mut m = Memory::empty();
    set_pages(&mut m, (ZONE_SIZE / 4096) as u32, (round_page(ro) / 4096) as u32, Access::Read);
    set_pages(&mut m, (rw_start / 4096) as u32, (round_page(rw) / 4096 + z) as u32, Access::Write);
    set_pages(&mut m, ((stack_end - round_page(s)) / 4096) as u32, (round_page(s) / 4096) as u32, Access::Write);
    set_pages(&mut m, (arg_start / 4096) as u32, (round_page(a.len() as u64) / 4096) as u32, Access::Read);
    write_bytes(&mut m, ZONE_SIZE as u32, &jb.ro);
    write_bytes(&mut m, rw_start as u32, &jb.rw);
    write_bytes(&mut m, arg_start as u32, a);
    let mut regs: Regs = [0; 13];
    regs[0] = TWO32 - 65536;
    regs[1] = stack_end;
    regs[7] = arg_start;
    regs[8] = a.len() as u64;
    Some((jb.code, regs, m))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A blob from its parts: E(|j|) ++ E_1(z) ++ E(|c|) ++ E_z(j) ++ c ++ k (k given as packed octets).
    fn blob(jl: u64, z: u8, cl: u64, j: &[u8], c: &[u8], k: &[u8]) -> Vec<u8> {
        let mut v = Vec::new();
        encode_nat(jl, &mut v);
        v.push(z);
        encode_nat(cl, &mut v);
        v.extend_from_slice(j);
        v.extend_from_slice(c);
        v.extend_from_slice(k);
        v
    }

    #[test]
    fn parse_valid() {
        // Jump table of 2 entries, z = 2: [0x0201, 0x0403]; code [0, 1, 40]; mask 101 = 0b101.
        let p = blob(2, 2, 3, &[1, 2, 3, 4], &[0, 1, 40], &[0b101]);
        let b = parse(&p).expect("valid");
        assert_eq!(b.jump_table, vec![0x0201, 0x0403]);
        assert_eq!(b.code, vec![0, 1, 40]);
        assert_eq!(b.mask, vec![true, false, true]);
        // Empty program.
        let b = parse(&blob(0, 0, 0, &[], &[], &[])).expect("empty");
        assert!(b.code.is_empty() && b.mask.is_empty() && b.jump_table.is_empty());
        // z = 4: a full 32-bit entry.
        let b = parse(&blob(1, 4, 0, &[0xff, 0xff, 0xff, 0xff], &[], &[])).expect("z4");
        assert_eq!(b.jump_table, vec![u32::MAX]);
    }

    #[test]
    fn parse_rejects_bad_jump_length() {
        assert!(parse(&[]).is_none()); // no E(|j|)
        assert!(parse(&[0x80]).is_none()); // truncated E(|j|)
        assert!(parse(&[0x80, 0x05, 0, 0]).is_none()); // non-canonical E(|j|)
    }

    #[test]
    fn parse_rejects_too_many_entries() {
        let mut p = Vec::new();
        encode_nat((1 << 24) + 1, &mut p);
        p.extend_from_slice(&[0, 0]);
        assert!(parse(&p).is_none());
        // Exactly 2^24 entries of z = 0 is fine as far as this check goes (and parses).
        let mut q = Vec::new();
        encode_nat(1 << 24, &mut q);
        q.extend_from_slice(&[0, 0]);
        assert!(parse(&q).is_some());
    }

    #[test]
    fn parse_rejects_missing_z() {
        assert!(parse(&[0]).is_none());
    }

    #[test]
    fn parse_rejects_z_above_4() {
        assert!(parse(&blob(0, 5, 0, &[], &[], &[])).is_none());
    }

    #[test]
    fn parse_rejects_bad_code_length() {
        assert!(parse(&[0, 0]).is_none()); // no E(|c|)
        assert!(parse(&[0, 0, 0x80]).is_none()); // truncated E(|c|)
    }

    #[test]
    fn parse_rejects_code_too_long() {
        let mut p = vec![0, 0];
        encode_nat((1 << 25) + 1, &mut p);
        assert!(parse(&p).is_none());
    }

    #[test]
    fn parse_rejects_short_jump_table() {
        assert!(parse(&blob(2, 2, 0, &[1, 2, 3], &[], &[])).is_none());
    }

    #[test]
    fn parse_rejects_short_code() {
        assert!(parse(&blob(0, 0, 3, &[], &[0, 1], &[])).is_none());
    }

    #[test]
    fn parse_rejects_mask_length() {
        assert!(parse(&blob(0, 0, 3, &[], &[0, 1, 2], &[])).is_none()); // 0 octets, need 1
        assert!(parse(&blob(0, 0, 3, &[], &[0, 1, 2], &[0, 0])).is_none()); // 2 octets, need 1
    }

    #[test]
    fn parse_rejects_padding_bit() {
        assert!(parse(&blob(0, 0, 3, &[], &[0, 1, 2], &[0b1000])).is_none()); // bit 3 is padding
        assert!(parse(&blob(0, 0, 3, &[], &[0, 1, 2], &[0b0111])).is_some());
    }

    #[test]
    fn parse_mask_second_octet() {
        // 10 mask bits in 2 octets: bits 0 and 9 set (bit 9 is bit 1 of the second octet).
        let b = parse(&blob(0, 0, 10, &[], &[0; 10], &[0b1, 0b10])).expect("valid");
        let want: Vec<bool> = (0..10).map(|i| i == 0 || i == 9).collect();
        assert_eq!(b.mask, want);
    }

    #[test]
    fn parse_rejects_padding_in_second_octet() {
        // 9 mask bits: bits 9..15 of the second octet are padding.
        assert!(parse(&blob(0, 0, 9, &[], &[0; 9], &[0, 0b10])).is_none());
        assert!(parse(&blob(0, 0, 9, &[], &[0; 9], &[0, 0b1])).is_some());
    }

    #[test]
    fn parse_code_size_boundary() {
        // |c| = Z_C is accepted, |c| = Z_C + 1 rejected, both otherwise well-formed.
        let n = 1usize << 25;
        assert!(parse(&blob(0, 0, n as u64, &[], &vec![0; n], &vec![0; n / 8])).is_some());
        let m = n + 1;
        assert!(parse(&blob(0, 0, m as u64, &[], &vec![0; m], &vec![0; (m + 7) / 8])).is_none());
    }

    #[test]
    fn v_inst_checks() {
        let code = [0u8, 1, 255];
        let mask = [true, false, true];
        assert!(v_inst(&code, &mask, 0)); // trap, a start
        assert!(!v_inst(&code, &mask, 1)); // not a start
        assert!(!v_inst(&code, &mask, 2)); // 255 is not an opcode
        assert!(!v_inst(&code, &mask, 3)); // out of range
        assert!(!v_inst(&code, &mask[..2], 0)); // |k| != |c|
    }

    /// A valid opcode that does not end a block (taken from the opcode table, not hard-coded).
    fn non_terminator() -> u8 {
        (0..=255u8).find(|&op| format_of(op).is_some() && !is_terminator(op)).unwrap()
    }

    #[test]
    fn v_blob_accepts_terminated_walk() {
        assert!(v_blob(&[0], &[true])); // trap
        let nt = non_terminator();
        assert!(v_blob(&[nt, 0], &[true, true])); // then trap
        assert!(v_blob(&[nt, 7, 0], &[true, false, true])); // an argument octet, then trap
    }

    #[test]
    fn v_blob_rejects_empty() {
        assert!(!v_blob(&[], &[]));
    }

    #[test]
    fn v_blob_rejects_unterminated_end() {
        let nt = non_terminator();
        assert!(!v_blob(&[0, nt], &[true, true])); // last instruction does not end a block
    }

    #[test]
    fn v_blob_rejects_invalid_instruction() {
        assert!(!v_blob(&[255, 0], &[true, true])); // 255 is not an opcode
        assert!(!v_blob(&[0, 0], &[true])); // |k| != |c|
    }

    #[test]
    fn deblob_checks() {
        let ok = blob(0, 0, 1, &[], &[0], &[1]);
        assert!(deblob(&ok, 0).is_some());
        assert!(deblob(&ok, 1).is_none()); // v_inst fails at 1
        let bad_walk = blob(0, 0, 2, &[], &[0, non_terminator()], &[0b11]);
        assert!(parse(&bad_walk).is_some());
        assert!(deblob(&bad_walk, 0).is_none()); // v_blob fails
        assert!(deblob(&[0, 5], 0).is_none()); // parse fails
    }
}

/// Copies of jam-codec's tests for the copied functions (see the module comment).
#[cfg(test)]
mod init_tests {
    use super::*;

    /// A standard blob with metadata `meta`, sections `o`, `w`, heap pages `z`, stack `s`, code `p`.
    fn std_blob(meta: &[u8], o: &[u8], w: &[u8], z: u64, s: u64, p: &[u8]) -> Vec<u8> {
        let mut b = Vec::new();
        encode_nat(meta.len() as u64, &mut b);
        b.extend_from_slice(meta);
        encode_fixed(3, o.len() as u64, &mut b);
        encode_fixed(3, w.len() as u64, &mut b);
        encode_fixed(2, z, &mut b);
        encode_fixed(3, s, &mut b);
        b.extend_from_slice(o);
        b.extend_from_slice(w);
        encode_fixed(4, p.len() as u64, &mut b);
        b.extend_from_slice(p);
        b
    }

    #[test]
    fn parse_std_ok() {
        let b = std_blob(&[9, 9], &[1, 2], &[3], 5, 70000, &[7, 8, 9]);
        let jb = parse_std(&b).unwrap();
        assert_eq!(jb.ro, vec![1, 2]);
        assert_eq!(jb.rw, vec![3]);
        assert_eq!(jb.heap_pages, 5);
        assert_eq!(jb.stack_size, 70000);
        assert_eq!(jb.code, vec![7, 8, 9]);
    }

    #[test]
    fn parse_std_empty_sections() {
        let jb = parse_std(&std_blob(&[], &[], &[], 0, 0, &[])).unwrap();
        assert!(jb.ro.is_empty() && jb.rw.is_empty() && jb.code.is_empty());
    }

    #[test]
    fn reject_bad_metadata_length_prefix() {
        // Only the E(|m|) decode fails: an empty blob.
        assert!(parse_std(&[]).is_none());
    }

    #[test]
    fn reject_metadata_past_end() {
        // |m| = 5 but only 2 octets follow.
        assert!(parse_std(&[5, 0, 0]).is_none());
    }

    #[test]
    fn reject_short_header() {
        // Metadata fine, then fewer than 11 header octets.
        let b = std_blob(&[], &[], &[], 0, 0, &[]);
        assert!(parse_std(&b[..b.len() - 5]).is_none());
        assert!(parse_std(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).is_none());
    }

    #[test]
    fn reject_ro_past_end() {
        let mut b = vec![0u8];
        encode_fixed(3, 10, &mut b);
        b.extend_from_slice(&[0; 8]);
        b.extend_from_slice(&[1; 9]);
        assert!(parse_std(&b).is_none());
    }

    #[test]
    fn reject_rw_past_end() {
        let mut b = vec![0u8];
        encode_fixed(3, 1, &mut b);
        encode_fixed(3, 10, &mut b);
        b.extend_from_slice(&[0; 5]);
        b.extend_from_slice(&[1; 5]);
        assert!(parse_std(&b).is_none());
    }

    #[test]
    fn reject_code_length_missing() {
        // Sections present, fewer than 4 octets for E4(|p|).
        let b = std_blob(&[], &[1], &[2], 0, 0, &[]);
        assert!(parse_std(&b[..b.len() - 1]).is_none());
    }

    #[test]
    fn reject_code_length_mismatch() {
        let mut b = std_blob(&[], &[1], &[2], 0, 0, &[3, 4]);
        b.push(0); // one trailing octet
        assert!(parse_std(&b).is_none());
        let b = std_blob(&[], &[1], &[2], 0, 0, &[3, 4]);
        assert!(parse_std(&b[..b.len() - 1]).is_none());
    }

    #[test]
    fn init_layout() {
        let b = std_blob(&[1], &[0xaa, 0xbb], &[0xcc], 2, 5000, &[0, 1]);
        let a = [0x11, 0x22, 0x33];
        let (code, regs, m) = standard_init(&b, &a).unwrap();
        assert_eq!(code, vec![0, 1]);
        let z = ZONE_SIZE as u32;
        let stack_end = (1u64 << 32) - 2 * ZONE_SIZE - INPUT_SIZE;
        let arg_start = (1u64 << 32) - ZONE_SIZE - INPUT_SIZE;
        assert_eq!(regs[0], (1u64 << 32) - (1 << 16));
        assert_eq!(regs[1], stack_end);
        assert_eq!(regs[7], arg_start);
        assert_eq!(regs[8], 3);
        for k in [2usize, 3, 4, 5, 6, 9, 10, 11, 12] {
            assert_eq!(regs[k], 0);
        }
        // Read-only section: one page, readable not writable.
        assert_eq!(m.read(z), 0xaa);
        assert_eq!(m.read(z + 1), 0xbb);
        assert!(m.readable(z + 4095) && !m.writable(z));
        assert!(!m.readable(z + 4096) && !m.readable(z - 1));
        // Read-write: one data page plus two heap pages.
        let rw = 2 * z + z;
        assert_eq!(m.read(rw), 0xcc);
        assert!(m.writable(rw) && m.writable(rw + 3 * 4096 - 1) && !m.readable(rw + 3 * 4096));
        // Stack: P(5000) = 8192 below stack_end.
        let se = stack_end as u32;
        assert!(m.writable(se - 8192) && m.writable(se - 1) && !m.readable(se) && !m.readable(se - 8193));
        // Arguments: one readable page.
        let ar = arg_start as u32;
        assert_eq!(m.read(ar + 2), 0x33);
        assert!(m.readable(ar + 4095) && !m.writable(ar) && !m.readable(ar + 4096));
    }

    #[test]
    fn init_rejects_long_args_alone() {
        let b = std_blob(&[], &[], &[], 0, 0, &[]);
        let a = vec![0u8; INPUT_SIZE as usize + 1];
        assert!(standard_init(&b, &a).is_none());
        let a = vec![0u8; INPUT_SIZE as usize];
        assert!(standard_init(&b, &a).is_some());
    }

    #[test]
    fn init_rejects_bad_blob_alone() {
        assert!(standard_init(&[5, 0], &[]).is_none());
    }

    #[test]
    fn parse_jam_blob_base_past_end() {
        // Only the `base > |b|` check catches this (`b.len() - base` would underflow).
        let b = std_blob(&[], &[], &[], 0, 0, &[]);
        assert!(parse_jam_blob(&b, b.len() + 1).is_none());
        assert!(parse_jam_blob(&b, 1).is_some());
    }

    #[test]
    fn parse_std_longer_sections() {
        let o: Vec<u8> = (0..30).collect();
        let w: Vec<u8> = (0..10).collect();
        let jb = parse_std(&std_blob(&[1, 2, 3], &o, &w, 1, 2, &[5; 7])).unwrap();
        assert_eq!(jb.ro, o);
        assert_eq!(jb.rw, w);
        assert_eq!(jb.code, vec![5; 7]);
    }

    #[test]
    fn reject_huge_metadata_length() {
        // E(|m|) of 2^64 - 1: only the metadata check rejects it before `pos + |m|` overflows.
        let mut b = Vec::new();
        encode_nat(u64::MAX, &mut b);
        b.extend_from_slice(&[0; 20]);
        assert!(parse_std(&b).is_none());
    }

    #[test]
    fn init_rw_after_one_zone_of_ro() {
        // |o| = Z_Z: the read-write section starts at 2 Z_Z + Z(|o|) = 3 Z_Z.
        let b = std_blob(&[], &vec![7u8; 65536], &[0xcc], 0, 0, &[]);
        let (_, _, m) = standard_init(&b, &[]).unwrap();
        let z = ZONE_SIZE as u32;
        assert_eq!(m.read(3 * z), 0xcc);
        assert!(m.writable(3 * z) && !m.readable(3 * z - 1) && m.readable(2 * z - 1));
        // Empty o: the read-write section starts at 2 Z_Z.
        let b = std_blob(&[], &[], &[0xdd], 0, 0, &[]);
        let (_, _, m) = standard_init(&b, &[]).unwrap();
        assert_eq!(m.read(2 * z), 0xdd);
    }

    #[test]
    fn init_fit_check_extremes() {
        // Large o, then the largest s with nothing else, then a long w with the most heap pages:
        // each is accepted (the fit check holds; no intermediate sum overflows or underflows).
        assert!(standard_init(&std_blob(&[], &vec![1u8; 400000], &[], 0, 0, &[]), &[]).is_some());
        assert!(standard_init(&std_blob(&[], &[], &[], 0, (1 << 24) - 1, &[]), &[]).is_some());
        let (_, _, m) = standard_init(&std_blob(&[], &[], &vec![2u8; 4096], 65535, 0, &[]), &[]).unwrap();
        assert!(m.writable(2 * ZONE_SIZE as u32 + 4096 * 65536 - 1));
        assert!(!m.readable(2 * ZONE_SIZE as u32 + 4096 * 65536));
    }

    /// The fit check $5\mathsf{Z}_Z + Z(|\mathbf{o}|) + Z(|\mathbf{w}| + z\mathsf{Z}_P) + Z(s) + \mathsf{Z}_I \le 2^{32}$ cannot fail: the
    /// field widths give $|\mathbf{o}|, |\mathbf{w}|, s < 2^{24}$ and $z < 2^{16}$, so the sum is at most
    /// $5 \cdot 2^{16} + 2^{24} + (2^{24} + 2^{28}) + 2^{24} + 2^{24} < 2^{32}$. So it has no negative test; this checks the
    /// largest heap and stack are accepted.
    #[test]
    fn init_fit_check_unreachable() {
        let max_sum = 5 * ZONE_SIZE + round_zone((1 << 24) - 1) + round_zone((1 << 24) - 1 + 65535 * 4096)
            + round_zone((1 << 24) - 1) + INPUT_SIZE;
        assert!(max_sum <= 1 << 32);
        let b = std_blob(&[], &[], &[], 65535, (1 << 24) - 1, &[]);
        assert!(standard_init(&b, &[]).is_some());
    }
}

#[cfg(test)]
mod codec_copy_tests {
    use super::*;

    fn fixed(l: usize, x: u64) -> Vec<u8> {
        let mut v = Vec::new();
        encode_fixed(l, x, &mut v);
        v
    }

    fn nat(x: u64) -> Vec<u8> {
        let mut v = Vec::new();
        encode_nat(x, &mut v);
        v
    }

    /// Independent reference straight from the paper's definition, in u128 to avoid overflow.
    fn nat_ref(x: u64) -> Vec<u8> {
        let x = x as u128;
        if x == 0 {
            return vec![0];
        }
        for l in 0..8u32 {
            if (1u128 << (7 * l)) <= x && x < (1u128 << (7 * (l + 1))) {
                let mut v = vec![(256 - (1u128 << (8 - l)) + (x >> (8 * l))) as u8];
                for k in 0..l {
                    v.push(((x >> (8 * k)) & 0xff) as u8);
                }
                return v;
            }
        }
        let mut v = vec![255];
        for k in 0..8 {
            v.push(((x >> (8 * k)) & 0xff) as u8);
        }
        v
    }

    #[test]
    fn nat_examples() {
        assert_eq!(nat(0), vec![0]);
        assert_eq!(nat(127), vec![127]);
        assert_eq!(nat(128), vec![0x80, 0x80]);
        assert_eq!(nat(0x3fff), vec![0xbf, 0xff]);
        assert_eq!(nat(0x4000), vec![0xc0, 0x00, 0x40]);
        assert_eq!(nat(u64::MAX), vec![0xff; 9]);
    }

    #[test]
    fn nat_matches_reference() {
        for k in 0..64 {
            for d in [0u64, 1, 2] {
                let a = (1u64 << k).wrapping_sub(d);
                let b = (1u64 << k).wrapping_add(d);
                assert_eq!(nat(a), nat_ref(a));
                assert_eq!(nat(b), nat_ref(b));
            }
        }
        let mut x: u64 = 0;
        for _ in 0..100_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x % 64);
            assert_eq!(nat(y), nat_ref(y));
        }
    }

    #[test]
    #[test]
    fn decode_round_trip() {
        let mut x: u64 = 0;
        for k in 0..64 {
            for v in [(1u64 << k).wrapping_sub(1), 1u64 << k, (1u64 << k) + 1] {
                let mut bs = vec![0xaa];
                encode_nat(v, &mut bs);
                bs.push(0x55);
                assert_eq!(decode_nat(&bs, 1), Some((v, bs.len() - 1)));
            }
        }
        for _ in 0..100_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x % 64);
            let bs = nat(y);
            assert_eq!(decode_nat(&bs, 0), Some((y, bs.len())));
        }
    }

    #[test]
    fn decode_rejects() {
        assert_eq!(decode_nat(&[], 0), None);
        assert_eq!(decode_nat(&[0x80], 0), None); // truncated
        assert_eq!(decode_nat(&[0x80, 0x05], 0), None); // non-canonical: 5 encodes as [5]
        assert_eq!(decode_nat(&[0xff, 1, 0, 0, 0, 0, 0, 0, 0], 0), None); // non-canonical: 1 encodes as [1]
        assert_eq!(decode_nat(&[0xff, 0, 0, 0, 0, 0, 0, 0, 1], 0), Some((1 << 56, 9)));
        assert_eq!(decode_nat(&[0xff; 8], 0), None); // truncated
        assert_eq!(decode_nat(&[7], 1), None);
        assert_eq!(decode_nat(&[7], 0), Some((7, 1)));
    }

    #[test]
    #[test]
    fn fixed_examples() {
        assert_eq!(fixed(0, 0x1234), Vec::<u8>::new());
        assert_eq!(fixed(1, 0x1234), vec![0x34]);
        assert_eq!(fixed(2, 0x1234), vec![0x34, 0x12]);
        assert_eq!(fixed(4, 0x0102_0304), vec![4, 3, 2, 1]);
        assert_eq!(fixed(8, u64::MAX), vec![0xff; 8]);
        assert_eq!(fixed(10, 0x0102), vec![2, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn fixed_appends() {
        let mut v = vec![9, 9];
        encode_fixed(3, 0x0a0b0c, &mut v);
        assert_eq!(v, vec![9, 9, 0x0c, 0x0b, 0x0a]);
    }

    #[test]
    fn fixed_matches_reference() {
        // Independent reference from the paper: octet k is floor(x / 256^k) mod 256.
        let mut x: u64 = 1;
        for _ in 0..10_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x % 64);
            for l in 0..12usize {
                let r: Vec<u8> = (0..l)
                    .map(|k| ((y as u128 >> (8 * k as u32)) & 0xff) as u8)
                    .collect();
                assert_eq!(fixed(l, y), r);
            }
        }
    }

    // Tests added for surviving mutants (`cargo mutants`); each targets one check.

    /// Truncation at a nonzero offset: the bound is `bs.len() - pos - 1`, so `pos` must count.
    #[test]
    fn decode_rejects_truncated_at_offset() {
        assert_eq!(decode_nat(&[7, 0x80], 1), None); // one octet missing after pos 1
        assert_eq!(decode_nat(&[7, 7, 0xc1, 0], 2), None); // needs 2 more octets, has 1
        assert_eq!(decode_nat(&[7, 0x80, 0x80], 1), Some((0x80, 3))); // complete: accepted
    }
}
