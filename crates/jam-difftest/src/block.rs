//! Differential cases for `jam_block`. Each line is checked by `lean/DiffTest/JamBlock.lean`.

use std::io::{self, Write};

use jam_codec::{Assurance, Block, Culprit, Disputes, Encode, Extrinsic, Fault, Judgment, Preimage, TicketProof, Verdict};

use crate::blocks::{bits_text, gen_guarantee, guarantee_text, join};
use crate::codec::gen_header;
use crate::disputes::{culprits_s, faults_s, verdicts_s};
use crate::{hex, Lcg};

/// `header_hash <ten header fields> <hash>`: the fields as `codec::gen_header` writes them, and
/// `jam_block::encode::header_hash` with the proved Blake2b.
fn header_hash_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let (h, fields) = gen_header(rng);
    let r = jam_block::encode::header_hash::<jam_hash::Blake2b>(&h);
    writeln!(w, "header_hash {fields} {}", hex(&r))
}

fn bytes<const N: usize>(rng: &mut Lcg) -> [u8; N] {
    core::array::from_fn(|_| rng.next() as u8)
}

/// A pseudo-random extrinsic: up to 3 tickets, preimages and assurances, up to 2 guarantees and up to
/// 2 verdicts (of up to 3 votes), culprits and faults.
pub fn gen_extrinsic(rng: &mut Lcg) -> Extrinsic {
    let n = |rng: &mut Lcg, k: u64| (rng.next() % k) as usize;
    let tickets = (0..n(rng, 4)).map(|_| TicketProof { attempt: rng.next() as u8, proof: bytes(rng) }).collect();
    let preimages = (0..n(rng, 4))
        .map(|_| {
            let len = n(rng, 41);
            Preimage { requester: rng.next() as u32, blob: (0..len).map(|_| rng.next() as u8).collect() }
        })
        .collect();
    let guarantees = (0..n(rng, 3)).map(|_| gen_guarantee(rng)).collect();
    let assurances = (0..n(rng, 4))
        .map(|_| {
            let len = n(rng, 11);
            Assurance {
                bitfield: (0..len).map(|_| rng.next() % 2 == 1).collect(),
                assurer: rng.next() as u16,
                signature: bytes(rng),
            }
        })
        .collect();
    let verdicts = (0..n(rng, 3))
        .map(|_| Verdict {
            target: bytes(rng),
            age: rng.next() as u32,
            votes: (0..n(rng, 4))
                .map(|_| Judgment { valid: rng.next() % 2 == 1, index: rng.next() as u16, signature: bytes(rng) })
                .collect(),
        })
        .collect();
    let culprits =
        (0..n(rng, 3)).map(|_| Culprit { target: bytes(rng), key: bytes(rng), signature: bytes(rng) }).collect();
    let faults = (0..n(rng, 3))
        .map(|_| Fault { target: bytes(rng), valid: rng.next() % 2 == 1, key: bytes(rng), signature: bytes(rng) })
        .collect();
    Extrinsic { tickets, preimages, guarantees, assurances, disputes: Disputes { verdicts, culprits, faults } }
}

/// The extrinsic's seven text fields: tickets (`attempt:proof`, `,`), preimages (`service:data`, `,`),
/// guarantees (`blocks::guarantee_text`, `~`), assurances (`bits:v:sig`, `,`), then the verdicts,
/// culprits and faults as `disputes.rs` writes them.
fn extrinsic_fields(x: &Extrinsic) -> String {
    let ts = join(x.tickets.iter().map(|t| format!("{}:{}", t.attempt, hex(&t.proof))).collect(), ",");
    let ps = join(x.preimages.iter().map(|p| format!("{}:{}", p.requester, hex(&p.blob))).collect(), ",");
    let gs = join(x.guarantees.iter().map(guarantee_text).collect(), "~");
    let as_ = join(
        x.assurances.iter().map(|a| format!("{}:{}:{}", bits_text(&a.bitfield), a.assurer, hex(&a.signature))).collect(),
        ",",
    );
    format!(
        "{ts} {ps} {gs} {as_} {} {} {}",
        verdicts_s(&x.disputes.verdicts),
        culprits_s(&x.disputes.culprits),
        faults_s(&x.disputes.faults)
    )
}

/// `extrinsic <seven extrinsic fields> <encoding> <hash>`: `Extrinsic::encode` and
/// `jam_block::encode::extrinsic_hash` with the proved Blake2b.
fn extrinsic_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let x = gen_extrinsic(rng);
    let mut e = Vec::new();
    x.encode(&mut e);
    let h = jam_block::encode::extrinsic_hash::<jam_hash::Blake2b>(&x);
    writeln!(w, "extrinsic {} {} {}", extrinsic_fields(&x), hex(&e), hex(&h))
}

/// `block <ten header fields> <seven extrinsic fields> <encoding>`: `Block::encode`.
fn block_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    let (header, hf) = gen_header(rng);
    let extrinsic = gen_extrinsic(rng);
    let xf = extrinsic_fields(&extrinsic);
    let b = Block { header, extrinsic };
    let mut e = Vec::new();
    b.encode(&mut e);
    writeln!(w, "block {hf} {xf} {}", hex(&e))
}

/// Writes every `jam-block` case.
pub fn cases(w: &mut impl Write, rng: &mut Lcg, n: usize) -> io::Result<()> {
    for _ in 0..n / 10 {
        header_hash_case(w, rng)?;
    }
    for _ in 0..n / 20 {
        extrinsic_case(w, rng)?;
    }
    for _ in 0..n / 40 {
        block_case(w, rng)?;
    }
    Ok(())
}
