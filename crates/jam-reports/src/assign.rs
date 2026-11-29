//! Guarantor assignments $\mathbf{M}$ and $\mathbf{M}^\ast$ (GP §11.3; jam-lean `rotate`, `permute`,
//! `blacklist`, `assignments`, `priorAssignments`).

use crate::ReportsInput;
use jam_codec::Hash;
use jam_collections::SortedSet;
use jam_hash::Blake2b256;
use jam_work::Params;

/// $a / b$ on natural numbers, 0 for $b = 0$ (jam-lean `Nat` division).
pub fn nat_div(a: u64, b: u64) -> u64 {
    if b == 0 {
        0
    } else {
        a / b
    }
}

/// $a \bmod b$ on natural numbers, $a$ for $b = 0$ (jam-lean `Nat` remainder).
pub fn nat_mod(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        a % b
    }
}

/// The null Ed25519 key $[2, 0, \ldots]$ (jam-lean `nullEdKey`).
pub fn null_ed_key() -> Hash {
    let mut k = [0u8; 32];
    k[0] = 2;
    k
}

/// $R(\mathbf{c}, n)$: each core index rotated by $n$, modulo $|\mathbf{c}| / 3$.
pub fn rotate(c: &[u64], n: u64) -> Vec<u64> {
    let m = (c.len() / 3) as u64;
    let mut out: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < c.len() {
        out.push(nat_mod(c[i] + n, m));
        i += 1;
    }
    out
}

/// $[\lfloor i / 3 \rfloor \mid i \leftarrow \mathbb{N}_v]$.
fn thirds(v: usize) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < v {
        out.push((i / 3) as u64);
        i += 1;
    }
    out
}

/// $P(v, e, t)$: $\mathcal{F}([\lfloor i/3 \rfloor], e)$ rotated by $\lfloor (t \bmod \mathsf{E}) / \mathsf{R} \rfloor$.
pub fn permute<H: Blake2b256>(params: &Params, v: usize, e: &Hash, t: u64) -> Vec<u64> {
    let s = jam_shuffle::shuffle_hash::<u64, H>(thirds(v), e);
    let n = nat_div(nat_mod(t, params.epoch_len as u64), params.rotation_period as u64);
    rotate(&s, n)
}

/// $\Phi(\mathbf{k})$: offenders' keys replaced by the null key.
pub fn blacklist(offenders: &SortedSet<Hash>, k: &[Hash]) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut i = 0;
    while i < k.len() {
        if offenders.contains(&k[i]) {
            out.push(null_ed_key());
        } else {
            out.push(k[i]);
        }
        i += 1;
    }
    out
}

/// Guarantor assignments: a core per validator, and the validators' (filtered) keys.
pub struct Assignments {
    pub cores: Vec<u64>,
    pub keys: Vec<Hash>,
}

/// $\mathbf{M} = (P(|\kappa'|, \eta'_2, \tau'), \Phi(\kappa'))$.
pub fn assignments<H: Blake2b256>(params: &Params, i: &ReportsInput) -> Assignments {
    Assignments {
        cores: permute::<H>(params, i.active_ed.len(), &i.entropy2, i.slot as u64),
        keys: blacklist(&i.offenders, &i.active_ed),
    }
}

/// $\mathbf{M}^\ast$: $\mathbf{M}$ under the previous rotation, with $(\kappa', \eta'_2)$ when
/// $\tau' - \mathsf{R}$ (truncated at 0) is in $\tau'$'s epoch, $(\lambda', \eta'_3)$ otherwise.
pub fn prior_assignments<H: Blake2b256>(params: &Params, i: &ReportsInput) -> Assignments {
    let r = params.rotation_period as u64;
    let slot = i.slot as u64;
    let t = if slot >= r { slot - r } else { 0 };
    let e = params.epoch_len as u64;
    if nat_div(t, e) == nat_div(slot, e) {
        Assignments {
            cores: permute::<H>(params, i.active_ed.len(), &i.entropy2, t),
            keys: blacklist(&i.offenders, &i.active_ed),
        }
    } else {
        Assignments {
            cores: permute::<H>(params, i.previous_ed.len(), &i.entropy3, t),
            keys: blacklist(&i.offenders, &i.previous_ed),
        }
    }
}
