//! The VRF transcript before its first squeeze (jam-lean `Thin.Transcript`): the octets absorbed
//! after `suite_id`. A squeeze reads the counter-mode stream
//! $\text{SHA-512}(\text{seed} \frown \text{enc}_{64}(i))$ with
//! $\text{seed} = \text{SHA-512}(\text{suite\_id} \frown \text{absorbed})$.

use crate::bytes::{push_all, push_u64_le};
use crate::Sha512;

/// suite_id: "Bandersnatch-SHA512-ELL2-v1".
pub const SUITE_ID: [u8; 27] = [66, 97, 110, 100, 101, 114, 115, 110, 97, 116, 99, 104, 45, 83, 72, 65, 53, 49, 50, 45, 69, 76, 76, 50, 45, 118, 49];

pub const TAG_THIN_VRF: u8 = 0x01;
pub const TAG_POINT_TO_HASH: u8 = 0x20;
pub const TAG_DELINEARIZE: u8 = 0x30;
pub const TAG_CHALLENGE: u8 = 0x40;
pub const TAG_HASH_TO_CURVE: u8 = 0x60;

/// The first `n` octets squeezed from a transcript that absorbed `absorbed`.
pub fn squeeze<H: Sha512>(absorbed: &[u8], n: usize) -> Vec<u8> {
    let mut m: Vec<u8> = Vec::new();
    push_all(&mut m, &SUITE_ID);
    push_all(&mut m, absorbed);
    let seed = H::sha512(&m);
    let blocks = (n + 63) / 64;
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < blocks {
        let mut mi: Vec<u8> = Vec::new();
        push_all(&mut mi, &seed);
        push_u64_le(&mut mi, i as u64);
        let h = H::sha512(&mi);
        push_all(&mut out, &h);
        i += 1;
    }
    let mut res: Vec<u8> = Vec::new();
    let mut j = 0;
    while j < n && j < out.len() {
        res.push(out[j]);
        j += 1;
    }
    res
}
