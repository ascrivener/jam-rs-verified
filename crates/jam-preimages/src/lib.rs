//! Preimage integration (GP v0.8.1 §12.4), as jam-lean's `JAM.preimages` (`JAM/Preimages.lean`):
//! the preimages extrinsic $\mathbf{E}_P$ is checked against the prior accounts $\delta$, then
//! integrated into the accounts $\delta^\ddagger$ after accumulation at timeslot $\tau'$.
//!
//! The errors and their order are jam-lean's: the count bound, the data bound, the order, then
//! providability. The hash $\mathcal{H}$ (Blake2b-256) is a parameter: [`jam_hash::Blake2b256`].
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, no `dyn`.

#![forbid(unsafe_code)]

use jam_account::Accounts;
use jam_hash::Blake2b256;
use jam_codec::Preimage;

/// Why a preimages extrinsic is invalid (jam-lean `PreimageError`, the vectors' names).
pub enum PreimageError {
    NotSortedUnique,
    Unneeded,
    TooMany,
    TooMuchData,
}

/// $|\mathbf{E}_P|$'s bound (jam-lean `Constants.Cmaxxtpreimageslen`).
pub const MAX_PREIMAGES: usize = 256;
/// The bound on $\sum |\mathbf{d}|$ over $\mathbf{E}_P$ (jam-lean `Constants.Cmaxxtpreimagesdatasize`).
pub const MAX_DATA: u64 = 33554432;

/// `a` is lexicographically below `b`.
fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    a.len() < b.len()
}

/// The order on $\mathbf{E}_P$'s pairs: by service, then by the data (jam-lean `preimageLt`).
pub fn preimage_lt(a: &Preimage, b: &Preimage) -> bool {
    if a.requester < b.requester {
        true
    } else if a.requester == b.requester {
        bytes_lt(&a.blob, &b.blob)
    } else {
        false
    }
}

/// $\mathbf{E}_P$ is strictly ascending (jam-lean `preimagesOrdered`).
pub fn ordered(xs: &[Preimage]) -> bool {
    let mut i = 1;
    while i < xs.len() {
        if !preimage_lt(&xs[i - 1], &xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// $\sum |\mathbf{d}| \le$ [`MAX_DATA`], without overflow.
pub fn data_fits(xs: &[Preimage]) -> bool {
    let mut s: u64 = 0;
    let mut i = 0;
    while i < xs.len() {
        let l = xs[i].blob.len() as u64;
        if l > MAX_DATA - s {
            return false;
        }
        s += l;
        i += 1;
    }
    true
}

/// $\mathbf{l}[h, z] = []$ in account `a`.
fn request_empty<H: Blake2b256>(a: &jam_account::ServiceAccount, h: &[u8; 32], z: u64) -> bool {
    match a.request_get::<H>(h, z) {
        Some(t) => t.is_empty(),
        None => false,
    }
}

/// $Y(\mathbf{d}, s, \mathbf{i})$ (GP §12.2, jam-lean `providable`).
pub fn providable<H: Blake2b256>(d: &Accounts, s: u32, i: &[u8]) -> bool {
    match d.get(&s) {
        Some(a) => request_empty::<H>(a, &H::hash256(i), i.len() as u64),
        None => false,
    }
}

/// Every pair of $\mathbf{E}_P$ is providable in `d`.
pub fn all_providable<H: Blake2b256>(d: &Accounts, xs: &[Preimage]) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if !providable::<H>(d, xs[i].requester, &xs[i].blob) {
            return false;
        }
        i += 1;
    }
    true
}

/// One step of $I$ (GP §12.2): integrate `p` if its request is still `[]`.
pub fn integrate_one<H: Blake2b256>(d: &mut Accounts, slot: u32, p: &Preimage) {
    let h = H::hash256(&p.blob);
    let z = p.blob.len() as u64;
    match d.get_mut(&p.requester) {
        Some(a) => {
            if request_empty::<H>(a, &h, z) {
                let _ = a.request_set::<H>(&h, z as u32, &[slot]);
                a.preimages.insert(h, p.blob.clone());
            }
        }
        None => {}
    }
}

/// The preimage transition (jam-lean `preimages`): check $\mathbf{E}_P$ against `prior` ($\delta$),
/// then integrate it into `post_acc` ($\delta^\ddagger$) at timeslot `slot` ($\tau'$).
pub fn preimages<H: Blake2b256>(prior: &Accounts, post_acc: Accounts, xs: &[Preimage], slot: u32) -> Result<Accounts, PreimageError> {
    if xs.len() > MAX_PREIMAGES {
        return Err(PreimageError::TooMany);
    }
    if !data_fits(xs) {
        return Err(PreimageError::TooMuchData);
    }
    if !ordered(xs) {
        return Err(PreimageError::NotSortedUnique);
    }
    if !all_providable::<H>(prior, xs) {
        return Err(PreimageError::Unneeded);
    }
    let mut d = post_acc;
    let mut i = 0;
    while i < xs.len() {
        integrate_one::<H>(&mut d, slot, &xs[i]);
        i += 1;
    }
    Ok(d)
}

#[cfg(test)]
mod tests;
