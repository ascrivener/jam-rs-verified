//! The JAM conformance-fuzzer target around the proved block import (jam-fuzzing fuzzer protocol
//! v1). See docs/fuzz-target.md.
//!
//! **What is proved:** block import. Each `ImportBlock` decodes the block with the proved
//! `jam_codec::decode_block` and imports it with `jam_block::import::import_block`, the Rust entry
//! point of the headline theorems (lean/Refines/JamBlock/Wrapper.lean), with the proved crypto it
//! fixes and the proved PVM interpreter as Ψ_M, under the theorems' hypotheses.
//!
//! **What is glue (not proved):** everything in this crate: the wire messages, the state's
//! key-values ↔ `State`, the session's held states, ancestry and forks, the socket server.

pub mod kv;
pub mod params;
pub mod reader;
pub mod session;
pub mod wire;

use std::io::{Read, Write};
use std::path::Path;

use jam_ring::srs::Srs;
use jam_work::Params;

use session::{Level, Session};

/// The ring SRS (the zcash BLS12-381 powers of τ, 2^11 G1 points), as the trace harness and the
/// proofs' `hSrs` use it.
pub const SRS_BYTES: &[u8] = include_bytes!("../../jam-bls12381/data/bls12-381-srs-2-11-uncompressed-zcash.bin");

pub fn srs() -> Srs {
    jam_ring::srs::parse(SRS_BYTES).expect("the embedded SRS parses")
}

/// Serve one session over a stream until the peer closes it or the session ends.
pub fn serve<S: Read + Write>(stream: &mut S, params: &Params, srs: &Srs, level: Level, id: u64) {
    let mut s = Session::new(params, srs, level, id);
    loop {
        let msg = match wire::read_message(stream) {
            Ok(Some(m)) => m,
            Ok(None) => break,
            Err(e) => {
                if level >= Level::Warn {
                    eprintln!("[session {id}] read: {e}: closing");
                }
                break;
            }
        };
        let Some(resp) = s.handle(&msg) else { break };
        if let Err(e) = wire::write_message(stream, &resp) {
            if level >= Level::Warn {
                eprintln!("[session {id}] write: {e}: closing");
            }
            break;
        }
    }
    if level >= Level::Info {
        eprintln!("[session {id}] closed");
    }
}

/// The outcome of replaying a recorded session.
pub struct Replay {
    pub requests: usize,
    pub as_recorded: usize,
    pub mismatches: Vec<String>,
}

/// Replay a recorded session (jam-fuzzing `fuzz-proto/examples` layout: `NNNNNNNN_fuzzer_*.bin`
/// requests and `NNNNNNNN_target_*.bin` responses, without length prefixes) in-process, comparing
/// each response with the recorded one as minifuzz does: `PeerInfo` by fuzzer version and
/// features (no bit beyond ancestry and forks), `Error` by kind only, everything else octet for
/// octet.
pub fn replay(dir: &Path, params: &Params, srs: &Srs, level: Level) -> std::io::Result<Replay> {
    let mut names: Vec<String> = std::fs::read_dir(dir)?
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().to_string())
        .filter(|n| n.ends_with(".bin"))
        .collect();
    names.sort();
    let fuzzer: Vec<&String> = names.iter().filter(|n| n.contains("_fuzzer_")).collect();
    let target: Vec<&String> = names.iter().filter(|n| n.contains("_target_")).collect();
    let mut out = Replay { requests: fuzzer.len(), as_recorded: 0, mismatches: Vec::new() };
    if fuzzer.len() != target.len() {
        out.mismatches.push(format!("{} requests but {} responses", fuzzer.len(), target.len()));
        return Ok(out);
    }
    let mut s = Session::new(params, srs, level, 0);
    for (f, t) in fuzzer.iter().zip(target.iter()) {
        let req = std::fs::read(dir.join(f))?;
        let want = std::fs::read(dir.join(t))?;
        let Some(got) = s.handle(&req) else {
            out.mismatches.push(format!("{f}: the session closed"));
            break;
        };
        let ok = match (got.first(), want.first()) {
            (Some(0), Some(0)) => {
                // fuzz version (octet 1) equal, features (octets 2..6) within ancestry | forks
                got.len() > 6 && got[1] == want[1] && {
                    let feat = u32::from_le_bytes([got[2], got[3], got[4], got[5]]);
                    feat & !session::SUPPORTED_FEATURES == 0
                }
            }
            (Some(255), Some(255)) => true,
            _ => got == want,
        };
        if ok {
            out.as_recorded += 1;
        } else {
            out.mismatches.push(format!("{f}: response differs from {t}"));
        }
    }
    Ok(out)
}
