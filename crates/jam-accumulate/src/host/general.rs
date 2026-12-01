//! The general host functions accumulation uses (GP v0.8.1 Appendix B, `sec:generalfunctions`;
//! jam-lean's `JAM/Host/General.lean`): `gas`, `grow_heap`, `fetch` (in the accumulate context),
//! `lookup`, `read` and `info`, with the common rules (#533): charge $g$ first; with $\varrho < g$ the
//! result is $\infty$ with all gas consumed and registers and memory unchanged.
//!
//! Each function returns the exit reason and the gas left, and updates `regs` and `mem` in place.
//! Proved equal to jam-lean in `lean/Refines/JamAccumulate/General.lean`.

use jam_account::{Accounts, ServiceAccount};
use jam_hash::Blake2b256;
use jam_codec::{encode_fixed, encode_var_seq, Encode};
use jam_pvm::mem::{read_n, write_n, Mem};
use jam_pvm::memory::Perm;
use jam_pvm::program::Regs;
use jam_pvm::psi_h::HostStatus;
use jam_work::{AccumulateInput, Params};

/// NONE $= 2^{64} - 1$ (GP Appendix B, host-call result constants).
pub const NONE: u64 = u64::MAX;
/// WHAT $= 2^{64} - 2$.
pub const WHAT: u64 = u64::MAX - 1;
/// OOB $= 2^{64} - 3$.
pub const OOB: u64 = u64::MAX - 2;
/// WHO $= 2^{64} - 4$.
pub const WHO: u64 = u64::MAX - 3;
/// FULL $= 2^{64} - 5$.
pub const FULL: u64 = u64::MAX - 4;
/// CORE $= 2^{64} - 6$.
pub const CORE: u64 = u64::MAX - 5;
/// CASH $= 2^{64} - 7$.
pub const CASH: u64 = u64::MAX - 6;
/// LOW $= 2^{64} - 8$.
pub const LOW: u64 = u64::MAX - 7;
/// HUH $= 2^{64} - 9$.
pub const HUH: u64 = u64::MAX - 8;
/// OK $= 0$.
pub const OK: u64 = 0;

/// $\mathsf{Z}_P$, the page size.
const PAGE: u64 = 4096;
/// $\mathsf{Z}_Z$, the zone size.
const ZONE: u64 = 1 << 16;
/// $\mathsf{Z}_I$, the maximum input size.
const INPUT: u64 = 1 << 24;

/// $\mathcal{G}(L, \ell) = \lceil L \cdot \ell / 1024 \rceil$ (GP eq. `fnmemgas`), or `None` if it is at
/// least $2^{64}$ (then $\varrho < g$, since $\varrho < 2^{64}$). For $L < 2^{20}$ it is computed as
/// $L \lfloor \ell / 1024 \rfloor + \lceil L (\ell \bmod 1024) / 1024 \rceil$, with the first product
/// checked against $2^{64}$ before it is formed, so nothing overflows. (`read` charges $L = 1736$,
/// where $L \lfloor \ell / 1024 \rfloor$ alone can exceed $2^{64} - 1$.)
///
/// Refines `JAM.memGas L ℓ`.
pub fn mem_gas(l: u64, len: u64) -> Option<u64> {
    let q = len / 1024;
    let lo = (l * (len % 1024) + 1023) / 1024;
    if l != 0 && q > (u64::MAX - lo) / l {
        None
    } else {
        Some(l * q + lo)
    }
}

/// $a + b$, or `None` if $b$ is already beyond $2^{64} - 1$ or the sum exceeds it.
pub(crate) fn add_gas(a: u64, b: Option<u64>) -> Option<u64> {
    match b {
        None => None,
        Some(b) => {
            if a > u64::MAX - b {
                None
            } else {
                Some(a + b)
            }
        }
    }
}

/// The common rules' charge: the gas left after paying `g` (`None` for $g$ beyond $2^{64} - 1$), or
/// `None` if $\varrho < g$.
pub(crate) fn charge(gas: u64, g: Option<u64>) -> Option<u64> {
    match g {
        None => None,
        Some(g) => {
            if gas < g {
                None
            } else {
                Some(gas - g)
            }
        }
    }
}

/// $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}_\mu$ (or $\mathbb{V}^\ast_\mu$ with `write`), checked page by page.
fn range_ok<M: Mem>(m: &M, a: u64, n: u64, write: bool) -> bool {
    if n == 0 {
        return true;
    }
    if a > (1u64 << 32) || n > (1u64 << 32) - a {
        return false;
    }
    let first = a / PAGE;
    let last = (a + n - 1) / PAGE;
    let mut p = first;
    while p <= last {
        let addr = (p * PAGE) as u32;
        let ok = if write { m.writable(addr) } else { m.readable(addr) };
        if !ok {
            return false;
        }
        p += 1;
    }
    true
}

/// $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}_\mu$.
///
/// Refines `PVM.Memory.rangeReadable μ a n`.
pub fn range_readable<M: Mem>(m: &M, a: u64, n: u64) -> bool {
    range_ok(m, a, n, false)
}

/// $\mathbb{N}_{a \dots + n} \subseteq \mathbb{V}^\ast_\mu$.
///
/// Refines `PVM.Memory.rangeWritable μ a n`.
pub fn range_writable<M: Mem>(m: &M, a: u64, n: u64) -> bool {
    range_ok(m, a, n, true)
}

/// $\mu_{o \dots + n}$ if readable.
///
/// Refines `JAM.AccHost.readMem μ o n`.
pub fn read_mem<M: Mem>(m: &M, o: u64, n: u64) -> Option<Vec<u8>> {
    if !range_readable(m, o, n) {
        return None;
    }
    let mut out: Vec<u8> = Vec::new();
    if n > 0 {
        read_n(m, o as u32, n as usize, &mut out);
    }
    Some(out)
}

/// The shared tail of `fetch`, `lookup`, `read` and `info` once the value $\mathbf{v}$ is known (not
/// $\nabla$): ☇ if $\mathbb{N}_{o \dots + l} \not\subseteq \mathbb{V}^\ast_\mu$; NONE if $\mathbf{v} = \emptyset$; otherwise
/// $\varphi'_7 = |\mathbf{v}|$ and $\mu'_{o \dots + l} = \mathbf{v}_{f \dots + l}$, with $f = \min(f_0, |\mathbf{v}|)$,
/// $l = \min(z, |\mathbf{v}| - f)$ and $|\emptyset| = 0$ (jam-lean; finding F3).
///
/// Refines `JAM.writeValue` on `.ok v`.
pub fn write_value<M: Mem>(
    gas: u64,
    regs: &mut Regs,
    m: &mut M,
    v: Option<&[u8]>,
    o: u64,
    f0: u64,
    z: u64,
) -> (HostStatus, u64) {
    let len: u64 = match v {
        Some(v) => v.len() as u64,
        None => 0,
    };
    let f = if f0 < len { f0 } else { len };
    let l = if z < len - f { z } else { len - f };
    if !range_writable(m, o, l) {
        return (HostStatus::Panic, gas);
    }
    match v {
        None => {
            regs[7] = NONE;
        }
        Some(v) => {
            regs[7] = v.len() as u64;
            if l > 0 {
                write_n(m, o as u32, &v[f as usize..(f + l) as usize]);
            }
        }
    }
    (HostStatus::Cont, gas)
}

/// $\Omega_G$, `gas` = 0: $\varphi'_7 = \varrho^\ast$, $g = \mathsf{M}_G = 48$.
///
/// Refines `JAM.hostGas`.
pub fn host_gas(gas: u64, regs: &mut Regs) -> (HostStatus, u64) {
    match charge(gas, Some(48)) {
        None => (HostStatus::Oog, 0),
        Some(g) => {
            regs[7] = g;
            (HostStatus::Cont, g)
        }
    }
}

/// $Q(x) = \mathsf{Z}_Z \lceil x / \mathsf{Z}_Z \rceil$, for $x < 2^{32}$.
fn round_zone(x: u64) -> u64 {
    ZONE * ((x + ZONE - 1) / ZONE)
}

/// The heap's page bounds $(a, b)$ for the standard program `code` (GP v0.8.1 $\Omega_{\text{♊}}$; GP #538).
///
/// Refines `JAM.heapBounds`.
pub fn heap_bounds(code: &[u8]) -> (u64, u64) {
    let (ro_len, stack) = match jam_pvm::blob::parse_std(code) {
        Some(jb) => (jb.ro.len() as u64, jb.stack_size as u64),
        None => (0, 0),
    };
    let a = (2 * ZONE + round_zone(ro_len)) / PAGE;
    let top = (1u64 << 32) - 3 * ZONE - INPUT;
    let b = top.saturating_sub(round_zone(stack)) / PAGE;
    (a, b)
}

/// The number of writable pages in $\mathbb{N}_{a \dots b}$.
///
/// Known hot spot: up to $2^{20}$ `writable` queries per call (docs/jam-accumulate.md).
pub fn count_writable<M: Mem>(m: &M, a: u64, b: u64) -> u64 {
    let mut c: u64 = 0;
    let mut p = a;
    while p < b {
        if m.writable((p * PAGE) as u32) {
            c += 1;
        }
        p += 1;
    }
    c
}

/// $\Omega_{\text{♊}}$, `grow_heap` = 1: grow the read-write region of the standard program `code` to page
/// $\varphi_7$; $\varphi'_7$ is the new top $h$ or $\varphi_7$, $g = \mathsf{M}_{\text{♊},c} + (\varphi'_7 - h) \mathsf{M}_{\text{♊},p}$.
///
/// Refines `JAM.hostGrowHeap`.
pub fn host_grow_heap<M: Mem>(gas: u64, regs: &mut Regs, m: &mut M, code: &[u8]) -> (HostStatus, u64) {
    let (a, b) = heap_bounds(code);
    let c = if a < b { count_writable(m, a, b) } else { 0 };
    let h = a + c;
    let w = regs[7];
    let r7 = if w <= h || w > b { h } else { w };
    let g = 275 + (r7 - h) * 121;
    match charge(gas, Some(g)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            regs[7] = r7;
            let mut p = a;
            while p < r7 {
                m.set_page((p * PAGE) as u32, Perm::Write);
                p += 1;
            }
            (HostStatus::Cont, left)
        }
    }
}

/// $(\mathsf{M}_{Y,c,c}, \mathsf{M}_{Y,c,\ell})$, `fetch`'s gas for case `c`.
///
/// Refines `JAM.Constants.CgasY`.
pub fn fetch_gas(c: u64) -> (u64, u64) {
    match c {
        0 => (390, 0),
        1 => (103, 0),
        2 => (80, 96),
        3 => (85, 96),
        4 => (85, 96),
        5 => (171, 0),
        6 => (171, 0),
        7 => (85, 96),
        8 => (84, 0),
        9 => (88, 0),
        10 => (111, 0),
        11 => (317, 0),
        12 => (250, 0),
        13 => (95, 96),
        14 => (287, 400),
        15 => (355, 344),
        _ => (80, 0),
    }
}

/// $\mathbf{v}$ of $\Omega_Y$ in the accumulate context (parameters, entropy $\eta'_0$, inputs $\mathbf{i}$;
/// no package, authorizer trace, item, imports or extrinsics): case 0 the parameters, 1 the entropy, 14
/// the inputs, 15 input $\varphi_{11}$; every other case $\emptyset$.
///
/// Refines `JAM.fetchValue` with `cx = {params, entropy := some η, accInputs := some i}`.
pub fn fetch_value(params: &Params, entropy: &[u8], inputs: &[AccumulateInput], c: u64, a: u64) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    if c == 0 {
        params.encode(&mut out);
        Some(out)
    } else if c == 1 {
        out.extend_from_slice(entropy);
        Some(out)
    } else if c == 14 {
        encode_var_seq(inputs, &mut out);
        Some(out)
    } else if c == 15 {
        if a < inputs.len() as u64 {
            inputs[a as usize].encode(&mut out);
            Some(out)
        } else {
            None
        }
    } else {
        None
    }
}

/// $\Omega_Y$, `fetch` = 2, in the accumulate context: $g = \mathsf{M}_{Y,c,c} + \mathcal{G}(\mathsf{M}_{Y,c,\ell}, \varphi_9)$.
///
/// Refines `JAM.hostFetch` with `cx = {params, entropy := some η, accInputs := some i}`.
pub fn host_fetch<M: Mem>(
    gas: u64,
    regs: &mut Regs,
    m: &mut M,
    params: &Params,
    entropy: &[u8],
    inputs: &[AccumulateInput],
) -> (HostStatus, u64) {
    let c = regs[10];
    let (gc, gl) = fetch_gas(c);
    match charge(gas, add_gas(gc, mem_gas(gl, regs[9]))) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let v = fetch_value(params, entropy, inputs, c, regs[11]);
            let (o, f0, z) = (regs[7], regs[8], regs[9]);
            match v {
                None => write_value(left, regs, m, None, o, f0, z),
                Some(v) => write_value(left, regs, m, Some(&v), o, f0, z),
            }
        }
    }
}

/// The account $\varphi_7$ names: $\mathbf{x}_s$ for $2^{64} - 1$, otherwise $\mathbf{d}[\varphi_7]$ if any.
///
/// Refines `JAM.namedAccount`.
pub fn named_account<'a>(this: &'a ServiceAccount, d: &'a Accounts, w: u64) -> Option<&'a ServiceAccount> {
    if w == u64::MAX {
        Some(this)
    } else if w > u32::MAX as u64 {
        None
    } else {
        d.get(&(w as u32))
    }
}

/// $\Omega_L$, `lookup` = 3: the preimage of the hash at $\varphi_8$ in the named account,
/// $g = \mathsf{M}_{L,c} + \mathcal{G}(\mathsf{M}_{L,\ell}, \varphi_{11})$.
///
/// Refines `JAM.hostLookup`.
pub fn host_lookup<M: Mem>(
    gas: u64,
    regs: &mut Regs,
    m: &mut M,
    this: &ServiceAccount,
    d: &Accounts,
) -> (HostStatus, u64) {
    match charge(gas, add_gas(600, mem_gas(248, regs[11]))) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let (o, f0, z) = (regs[9], regs[10], regs[11]);
            match read_mem(m, regs[8], 32) {
                None => (HostStatus::Panic, left),
                Some(hv) => {
                    let mut h = [0u8; 32];
                    let mut i = 0;
                    while i < 32 {
                        h[i] = hv[i];
                        i += 1;
                    }
                    match named_account(this, d, regs[7]) {
                        None => write_value(left, regs, m, None, o, f0, z),
                        Some(a) => match a.preimages.get(&h) {
                            None => write_value(left, regs, m, None, o, f0, z),
                            Some(p) => write_value(left, regs, m, Some(p), o, f0, z),
                        },
                    }
                }
            }
        }
    }
}

/// $\Omega_R$, `read` = 4: the storage value under the key at $\varphi_8$ (length $\varphi_9$) of the named
/// account, $g = \mathsf{M}_{R,c} + \mathcal{G}(\mathsf{M}_{R,k,\ell}, \varphi_9) + \mathcal{G}(\mathsf{M}_{R,v,\ell}, \varphi_{12})$.
///
/// Refines `JAM.hostRead`.
pub fn host_read<Hs: Blake2b256, M: Mem>(
    gas: u64,
    regs: &mut Regs,
    m: &mut M,
    this: &ServiceAccount,
    d: &Accounts,
) -> (HostStatus, u64) {
    let (ko, kz) = (regs[8], regs[9]);
    let g = match add_gas(2407, mem_gas(1736, kz)) {
        None => None,
        Some(g) => add_gas(g, mem_gas(248, regs[12])),
    };
    match charge(gas, g) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let (o, f0, z) = (regs[10], regs[11], regs[12]);
            match read_mem(m, ko, kz) {
                None => (HostStatus::Panic, left),
                Some(k) => match named_account(this, d, regs[7]) {
                    None => write_value(left, regs, m, None, o, f0, z),
                    Some(a) => match a.storage_get::<Hs>(&k) {
                        None => write_value(left, regs, m, None, o, f0, z),
                        Some(v) => write_value(left, regs, m, Some(v), o, f0, z),
                    },
                },
            }
        }
    }
}

/// The octets `info` returns for an account: $\mathcal{E}(c, \mathcal{E}_4(u, u'), \mathcal{E}_8(b, b', a_t, g, m, a_o),
/// \mathcal{E}_4(a_i), \mathcal{E}_8(f), \mathcal{E}_4(r, a, p))$; $a_t$ is encoded modulo $2^{64}$, as $\mathcal{E}_8$ does.
///
/// Refines `JAM.infoValue`.
pub fn info_value(a: &ServiceAccount) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(&a.code_hash);
    encode_fixed(4, a.supervisor as u64, &mut out);
    encode_fixed(4, a.supervisor_created as u64, &mut out);
    encode_fixed(8, a.balance, &mut out);
    encode_fixed(8, a.supervisor_balance, &mut out);
    encode_fixed(8, a.min_balance() as u64, &mut out);
    encode_fixed(8, a.min_acc_gas, &mut out);
    encode_fixed(8, a.min_memo_gas, &mut out);
    encode_fixed(8, a.octets, &mut out);
    encode_fixed(4, a.items as u64, &mut out);
    encode_fixed(8, a.gratis, &mut out);
    encode_fixed(4, a.created as u64, &mut out);
    encode_fixed(4, a.last_acc as u64, &mut out);
    encode_fixed(4, a.parent as u64, &mut out);
    out
}

/// $\Omega_I$, `info` = 6: information about the named account, $g = \mathsf{M}_I = 703$.
///
/// Refines `JAM.hostInfo`.
pub fn host_info<M: Mem>(
    gas: u64,
    regs: &mut Regs,
    m: &mut M,
    this: &ServiceAccount,
    d: &Accounts,
) -> (HostStatus, u64) {
    match charge(gas, Some(703)) {
        None => (HostStatus::Oog, 0),
        Some(left) => {
            let (o, f0, z) = (regs[8], regs[9], regs[10]);
            match named_account(this, d, regs[7]) {
                None => write_value(left, regs, m, None, o, f0, z),
                Some(a) => {
                    let v = info_value(a);
                    write_value(left, regs, m, Some(&v), o, f0, z)
                }
            }
        }
    }
}
