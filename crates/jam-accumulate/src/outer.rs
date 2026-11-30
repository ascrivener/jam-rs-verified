//! The outer accumulation of GP v0.8.1 §12.2 as jam-lean's `JAM/Accumulation.lean` defines it:
//! the transfer partition $T$ (`partition_xfers`) so far; $\Delta_1$, $\Delta_*$, $\Delta_+$ and the
//! accumulation STF come next. Proved equal to jam-lean in `lean/Refines/JamAccumulate/Outer.lean`.

use crate::accumulation::AccumulationError;
use crate::ctx::{PartialState, Provision};
use jam_collections::SortedSet;
use jam_account::{effective_supervisor, Accounts};
use jam_work::DeferredTransfer;

/// The result of $\Psi_A$ / $\Delta_1$ (GP v0.8.1 eq. `acconeout`; jam-lean's `AccOut`): the post-state,
/// the services whose accounts the run modified, the transfers, the yield, the gas used and the
/// provisions (strictly ascending, as in `Implications`).
pub struct AccOut {
    pub state: PartialState,
    pub modified: SortedSet<u32>,
    pub xfers: Vec<DeferredTransfer>,
    pub yield_: Option<[u8; 32]>,
    pub gas_used: u64,
    pub provisions: Vec<Provision>,
}

/// $x \in s$ for a slice of service ids.
pub fn has(s: &[u32], x: u32) -> bool {
    let mut i: usize = 0;
    while i < s.len() {
        if s[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether some service in `i` other than `dest` has `dest` as its effective supervisor.
pub fn supervises_one(d: &Accounts, i: &[u32], dest: u32) -> bool {
    let mut k: usize = 0;
    while k < i.len() {
        if i[k] != dest && effective_supervisor(d, i[k]) == dest {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether transfer `t` waits for a later round (jam-lean `partitionXfers`'s `q`): its destination's
/// effective supervisor is accumulated (in `s`) or already receives a transfer (in `i`) and differs
/// from it, or it is itself the effective supervisor of another service in `i`.
pub fn waits(s: &[u32], d: &Accounts, i: &[u32], dest: u32) -> bool {
    let e = effective_supervisor(d, dest);
    let a = d.contains(&dest) && (has(s, e) || has(i, e)) && e != dest;
    a || supervises_one(d, i, dest)
}

/// $T(\mathbf{t}, \mathbf{s}, \mathbf{d})$ (GP v0.8.1 eq. `accseq`): the transfers accumulated in this
/// round ($\mathbf{t}^!$) and those deferred ($\mathbf{t}^Q$), each in their original order.
///
/// Refines `JAM.partitionXfers s d t []`.
pub fn partition_xfers(
    s: &[u32],
    d: &Accounts,
    t: &[DeferredTransfer],
) -> (Vec<DeferredTransfer>, Vec<DeferredTransfer>) {
    let mut bang: Vec<DeferredTransfer> = Vec::new();
    let mut wait: Vec<DeferredTransfer> = Vec::new();
    let mut i: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < t.len() {
        let dest = t[k].dest;
        let q = waits(s, d, &i, dest);
        if !q && d.contains(&dest) {
            i.push(dest);
        }
        if q {
            wait.push(t[k].clone());
        } else {
            bang.push(t[k].clone());
        }
        k += 1;
    }
    (bang, wait)
}

/// One service's step of $\mathbf{n}$ (GP v0.8.1 eq. `accpar`): add the accounts of `acc` (a service's
/// post-state accounts) that are not in $\mathcal{K}(\mathbf{d})$ to `n`; a key already in `n`, created
/// by another service, is a conflict and the block is invalid.
///
/// Refines `Spec.Acc.collectStep`, the step of `JAM.collectNew`.
pub fn collect_step(d: &Accounts, n: &Accounts, acc: &Accounts) -> Result<Accounts, AccumulationError> {
    let mut out = n.clone();
    let xs = acc.as_slice();
    let mut i: usize = 0;
    while i < xs.len() {
        let k = xs[i].key;
        if !d.contains(&k) {
            if n.contains(&k) {
                return Err(AccumulationError::NewServiceConflict(k));
            }
            out.insert(k, xs[i].value.clone());
        }
        i += 1;
    }
    Ok(out)
}

/// $R(o, a, b)$ (GP v0.8.1 eq. `accpar`): `b` if `a = o`, otherwise `a`.
///
/// Refines `JAM.pick`.
pub fn pick(o: u32, a: u32, b: u32) -> u32 {
    if a == o {
        b
    } else {
        a
    }
}

/// Whether $N$ discards service `s`'s outcome `os` (jam-lean's `discardIfBoth`): both `s` and its
/// effective supervisor `u` $\ne$ `s` modified `s` (`ou` is `u`'s outcome). A discarded outcome keeps
/// only its gas use and provisions, with the round's input state and nothing else.
pub fn discarded(s: u32, u: u32, os: &AccOut, ou: &AccOut) -> bool {
    os.modified.contains(&s) && u != s && ou.modified.contains(&s)
}
