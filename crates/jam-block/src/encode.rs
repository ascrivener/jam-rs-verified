//! The hashes a block commits to.

use jam_codec::{Encode, Hash, Header};
use jam_hash::Blake2b256;

/// $\mathcal{H}(\mathcal{E}(\mathbf{H}))$, a header's hash (GP §5; jam-lean `JAM.Header.hash`): Blake2b-256
/// of the full header encoding, seal included.
///
/// Refines `JAM.Header.hash`.
pub fn header_hash<H: Blake2b256>(h: &Header) -> Hash {
    let mut out: Vec<u8> = Vec::new();
    h.encode(&mut out);
    H::hash256(&out)
}
