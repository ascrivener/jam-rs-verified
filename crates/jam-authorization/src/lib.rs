//! The authorization transition of the Gray Paper v0.8.1, §8: the authorizer pools $\alpha$ and
//! the queue $\phi$, written in the subset of Rust that Aeneas translates. Each function is proved
//! equal to its jam-lean definition (`JAM/Authorization.lean`) in
//! `lean/Refines/JamAuthorization.lean`.
//!
//! The parameters $\mathsf{C}$ (core count) and $\mathsf{O}$ (pool size) are plain arguments; the
//! theorems take them equal to jam-lean's `params.coreCount` and `params.authPoolSize`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no arithmetic that can overflow.

#![forbid(unsafe_code)]

use jam_codec::Hash;

/// Whether two hashes are equal, octet by octet.
pub fn hash_eq(a: &Hash, b: &Hash) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// $\mathbf{s} \ominus \{v\}$ (GP §3, sequence subtraction): `xs` without its left-most element
/// equal to `v`; `xs` itself if there is none.
///
/// Refines `JAM.seqMinusLeft xs v`.
pub fn seq_minus_left(xs: &[Hash], v: &Hash) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    let mut found = false;
    let mut i = 0;
    while i < xs.len() {
        if !found && hash_eq(&xs[i], v) {
            found = true;
        } else {
            out.push(xs[i]);
        }
        i += 1;
    }
    out
}

/// A guarantee's core and authorizer hash $((g_\mathbf{r})_c, (g_\mathbf{r})_a)$, for each
/// $g \in \mathbf{E}_G$.
pub struct UsedAuth {
    pub core: u16,
    pub authorizer: Hash,
}

/// $F(c)$ (GP §8): the pool with the authorizer of each guarantee on core `c` removed in turn
/// (left-most occurrence), in the order of `used`.
///
/// Refines `JAM.poolUsed pool c used`.
pub fn pool_used(pool: &[Hash], c: usize, used: &[UsedAuth]) -> Vec<Hash> {
    let mut p: Vec<Hash> = Vec::new();
    let mut j = 0;
    while j < pool.len() {
        p.push(pool[j]);
        j += 1;
    }
    let mut i = 0;
    while i < used.len() {
        if used[i].core as usize == c {
            p = seq_minus_left(&p, &used[i].authorizer);
        }
        i += 1;
    }
    p
}

/// The last `n` elements of `p` followed by `next` if it is present, i.e. the last `n` of
/// $p \frown [\mathit{next}]$. Computed without forming $|p| + 1$, so nothing can overflow.
pub fn keep_last(p: &[Hash], next: Option<Hash>, n: usize) -> Vec<Hash> {
    let mut out: Vec<Hash> = Vec::new();
    if n == 0 {
        return out;
    }
    // The number of elements of p kept: n - 1 room is left for `next` when it is present.
    let room = match next {
        Some(_) => n - 1,
        None => n,
    };
    let mut i = if p.len() > room { p.len() - room } else { 0 };
    while i < p.len() {
        out.push(p[i]);
        i += 1;
    }
    if let Some(h) = next {
        out.push(h);
    }
    out
}

/// $\alpha'[c]$ (GP §8): the last $\mathsf{O}$ of $F(c)$ with the queue's entry for slot
/// $\mathbf{H}_T$ appended (indices into the queue are cyclic; an empty queue adds nothing).
///
/// Refines `JAM.poolNext params pool queue c slot used` with `params.authPoolSize = pool_size`.
pub fn pool_next(
    pool_size: usize,
    pool: &[Hash],
    queue: &[Hash],
    c: usize,
    slot: u32,
    used: &[UsedAuth],
) -> Vec<Hash> {
    let p = pool_used(pool, c, used);
    let next = if queue.is_empty() {
        None
    } else {
        Some(queue[(slot as usize) % queue.len()])
    };
    keep_last(&p, next, pool_size)
}

/// The authorization transition $\alpha \mapsto \alpha'$ (GP §8) for the block with timeslot
/// `slot`, given the posterior queues $\phi'$ and the guarantees' cores and authorizers. A core
/// past the end of `pools` or `queues` reads an empty pool or queue, as in jam-lean.
///
/// Refines `JAM.authorizations params pools queues slot used` with
/// `params.coreCount = core_count` and `params.authPoolSize = pool_size`.
pub fn authorizations(
    core_count: usize,
    pool_size: usize,
    pools: &[Vec<Hash>],
    queues: &[Vec<Hash>],
    slot: u32,
    used: &[UsedAuth],
) -> Vec<Vec<Hash>> {
    let mut out: Vec<Vec<Hash>> = Vec::new();
    let mut c = 0;
    while c < core_count {
        let empty: [Hash; 0] = [];
        let pool: &[Hash] = if c < pools.len() { &pools[c] } else { &empty };
        let queue: &[Hash] = if c < queues.len() { &queues[c] } else { &empty };
        out.push(pool_next(pool_size, pool, queue, c, slot, used));
        c += 1;
    }
    out
}

#[cfg(test)]
mod tests;
