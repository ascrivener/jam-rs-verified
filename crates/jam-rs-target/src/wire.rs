//! The fuzzer protocol v1 messages (jam-fuzzing `fuzz-proto/fuzz-v1.asn`, `fuzz-proto/README.md`).
//! Glue, not proved.
//!
//! Every message is ℰ (the JAM codec, GP Appendix C) of a `Message` choice: one discriminant
//! octet, then the variant's encoding. On the wire each message is prefixed by its length as a
//! 32-bit little-endian integer.
//!
//! | tag | message     | direction       |
//! |-----|-------------|-----------------|
//! | 0   | PeerInfo    | both            |
//! | 1   | Initialize  | fuzzer → target |
//! | 2   | StateRoot   | target → fuzzer |
//! | 3   | ImportBlock | fuzzer → target |
//! | 4   | GetState    | fuzzer → target |
//! | 5   | State       | target → fuzzer |
//! | 255 | Error       | target → fuzzer |
//!
//! `Header` and `Block` are decoded by the proved `jam_codec::header_at` and
//! `jam_codec::decode_block`.

use std::io::{Read, Write};

use jam_codec::{encode_fixed, encode_nat, Block, Hash, Header};

use crate::kv::Kvs;
use crate::reader::{Res, R};

/// `feature-ancestry` (2^0).
pub const FEATURE_ANCESTRY: u32 = 1;
/// `feature-fork` (2^1).
pub const FEATURE_FORK: u32 = 2;

/// The largest message accepted (a length prefix above it ends the session before any
/// allocation). A `full` state with large preimages fits comfortably.
pub const MAX_MESSAGE: usize = 1 << 30;

pub struct Version {
    pub major: u8,
    pub minor: u8,
    pub patch: u8,
}

pub struct PeerInfo {
    pub fuzz_version: u8,
    pub features: u32,
    pub jam_version: Version,
    pub app_version: Version,
    pub app_name: Vec<u8>,
}

/// An `AncestryItem`: (slot, header hash).
pub struct AncestryItem {
    pub slot: u32,
    pub hash: Hash,
}

/// A request from the fuzzer.
pub enum Request {
    PeerInfo(PeerInfo),
    Initialize { header: Header, kvs: Kvs, ancestry: Vec<AncestryItem> },
    ImportBlock(Block),
    GetState(Hash),
}

/// A response from the target.
pub enum Response {
    PeerInfo(PeerInfo),
    StateRoot(Hash),
    State(Kvs),
    Error(String),
}

fn version(r: &mut R) -> Res<Version> {
    Ok(Version { major: r.u8()?, minor: r.u8()?, patch: r.u8()? })
}

/// Decode one request (without its length prefix). `epoch_len` and `core_count` are the chain's,
/// which the header's and the extrinsic's encodings depend on.
pub fn decode_request(msg: &[u8], epoch_len: usize, core_count: usize) -> Res<Request> {
    let mut r = R::new(msg);
    let req = match r.u8()? {
        0 => Request::PeerInfo(PeerInfo {
            fuzz_version: r.u8()?,
            features: r.fixed(4)? as u32,
            jam_version: version(&mut r)?,
            app_version: version(&mut r)?,
            app_name: r.var()?,
        }),
        1 => {
            let (header, p) = jam_codec::header_at(r.b, r.p, epoch_len).ok_or("Initialize: bad header")?;
            r.p = p;
            let kvs = r.var_seq(|r| Ok((r.arr::<31>()?, r.var()?)))?;
            let ancestry = r.var_seq(|r| Ok(AncestryItem { slot: r.fixed(4)? as u32, hash: r.hash()? }))?;
            Request::Initialize { header, kvs, ancestry }
        }
        3 => {
            let b = jam_codec::decode_block(r.rest(), epoch_len, core_count).ok_or("ImportBlock: the block does not decode")?;
            return Ok(Request::ImportBlock(b));
        }
        4 => Request::GetState(r.hash()?),
        t => return Err(format!("unexpected request tag {t}")),
    };
    r.end()?;
    Ok(req)
}

fn put_version(v: &Version, out: &mut Vec<u8>) {
    out.push(v.major);
    out.push(v.minor);
    out.push(v.patch);
}

/// Encode one response (without its length prefix).
pub fn encode_response(resp: &Response) -> Vec<u8> {
    let mut out = Vec::new();
    match resp {
        Response::PeerInfo(p) => {
            out.push(0);
            out.push(p.fuzz_version);
            encode_fixed(4, p.features as u64, &mut out);
            put_version(&p.jam_version, &mut out);
            put_version(&p.app_version, &mut out);
            encode_nat(p.app_name.len() as u64, &mut out);
            out.extend_from_slice(&p.app_name);
        }
        Response::StateRoot(h) => {
            out.push(2);
            out.extend_from_slice(h);
        }
        Response::State(kvs) => {
            out.push(5);
            encode_nat(kvs.len() as u64, &mut out);
            for (k, v) in kvs {
                out.extend_from_slice(k);
                encode_nat(v.len() as u64, &mut out);
                out.extend_from_slice(v);
            }
        }
        Response::Error(m) => {
            out.push(255);
            encode_nat(m.len() as u64, &mut out);
            out.extend_from_slice(m.as_bytes());
        }
    }
    out
}

/// Read one length-prefixed message; `Ok(None)` at a clean end of stream.
pub fn read_message(r: &mut impl Read) -> std::io::Result<Option<Vec<u8>>> {
    let mut len = [0u8; 4];
    let mut got = 0;
    while got < 4 {
        let n = r.read(&mut len[got..])?;
        if n == 0 {
            if got == 0 {
                return Ok(None);
            }
            return Err(std::io::Error::new(std::io::ErrorKind::UnexpectedEof, "truncated length prefix"));
        }
        got += n;
    }
    let n = u32::from_le_bytes(len) as usize;
    if n > MAX_MESSAGE {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, format!("message of {n} octets")));
    }
    let mut msg = vec![0u8; n];
    r.read_exact(&mut msg)?;
    Ok(Some(msg))
}

/// Write one length-prefixed message.
pub fn write_message(w: &mut impl Write, msg: &[u8]) -> std::io::Result<()> {
    w.write_all(&(msg.len() as u32).to_le_bytes())?;
    w.write_all(msg)?;
    w.flush()
}
