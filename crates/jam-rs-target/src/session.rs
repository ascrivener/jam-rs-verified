//! One fuzzer session (one connection). Glue, not proved, except the call it makes:
//! block import is `jam_block::import::import_block`, the entry point of the headline theorems
//! `import_block_spec_interp` / `import_block_spec_pvm` (lean/Refines/JamBlock/Wrapper.lean), run
//! with the proved crypto it fixes and the proved PVM interpreter (`jam_accumulate::invoke::Interp`)
//! as Ψ_M.
//!
//! The session keeps, by header hash, the states it has produced (forks of depth 1 make the parent
//! of a block not always the last block imported) and, for each, the headers its chain retains:
//! the ancestor set 𝐀 of GP v0.8.1 §11.4.1, the last 𝖫 headers, oldest first. A state is kept as
//! its key-values and decoded again for each child, because the Rust `State` has no `Clone` (it is
//! kept Aeneas-friendly) and `import_block` consumes it.

use jam_accumulate::invoke::Interp;
use jam_block::encode::header_hash;
use jam_block::import::{import_block, BlockError};
use jam_block::serialize::state_root;
use jam_codec::{Block, Encode, Hash, Header};
use jam_hash::blake2b::Blake2b;
use jam_ring::srs::Srs;
use jam_work::Params;

use crate::kv::{decode_state, hex, kvs_of, Kvs};
use crate::wire::{
    decode_request, encode_response, AncestryItem, PeerInfo, Request, Response, Version, FEATURE_ANCESTRY,
    FEATURE_FORK,
};

/// The features this target supports. Ancestry: the headers imported in the session are the
/// ancestor set; `Initialize`'s ancestry items carry no header, so they cannot stand in for one
/// (see docs/fuzz-target.md). The handshake replies with the intersection of these and the
/// fuzzer's, never a bit the fuzzer did not offer.
pub const SUPPORTED_FEATURES: u32 = FEATURE_ANCESTRY | FEATURE_FORK;

/// At most this many states are kept. The fuzzer extends the chain only from original blocks and
/// forks have depth 1, so a handful suffices.
pub const MAX_ENTRIES: usize = 32;

pub const APP_NAME: &str = "jam-rs-verified";

/// Log levels of `JAM_FUZZ_LOG_LEVEL` (error < warn < info < debug < trace).
#[derive(Clone, Copy, PartialEq, PartialOrd)]
pub enum Level {
    Error,
    Warn,
    Info,
    Debug,
}

impl Level {
    pub fn parse(s: &str) -> Level {
        match s {
            "error" => Level::Error,
            "warn" => Level::Warn,
            "debug" | "trace" => Level::Debug,
            _ => Level::Info,
        }
    }
}

/// A state the session holds: σ after the block with header hash `hash` (or the `Initialize`
/// state), and the encoded headers its chain retains, ending with that block's header.
struct Entry {
    hash: Hash,
    kvs: Kvs,
    ancestors: Vec<Vec<u8>>,
}

pub struct Session<'a> {
    params: &'a Params,
    srs: &'a Srs,
    level: Level,
    /// The session's id, for the log.
    id: u64,
    initialized: bool,
    /// The states held, most recent first.
    entries: Vec<Entry>,
}

fn copy_srs(s: &Srs) -> Srs {
    Srs { g1: s.g1.clone(), g2: s.g2.clone() }
}

fn decode_header(bs: &[u8], epoch_len: usize) -> Option<Header> {
    jam_codec::decode_header(bs, epoch_len)
}

/// The stage that rejected the block, as jam-lean's `BlockError` constructors name them.
pub fn error_name(e: &BlockError) -> &'static str {
    match e {
        BlockError::Header(_) => "header",
        BlockError::Disputes(_) => "disputes",
        BlockError::Safrole(_) => "safrole",
        BlockError::Assurances(_) => "assurances",
        BlockError::Reports(_) => "reports",
        BlockError::Preimages(_) => "preimages",
        BlockError::Accumulation(_) => "accumulation",
        BlockError::Internal => "internal",
    }
}

impl<'a> Session<'a> {
    pub fn new(params: &'a Params, srs: &'a Srs, level: Level, id: u64) -> Session<'a> {
        Session { params, srs, level, id, initialized: false, entries: Vec::new() }
    }

    fn log(&self, l: Level, m: &str) {
        if l <= self.level {
            eprintln!("[session {}] {m}", self.id);
        }
    }

    /// Handle one message (without its length prefix): the response to send, or `None` when the
    /// session must end (the connection is closed without a reply, as the protocol requires for a
    /// malformed or unexpected message).
    pub fn handle(&mut self, msg: &[u8]) -> Option<Vec<u8>> {
        let req = match decode_request(msg, self.params.epoch_len as usize, self.params.core_count as usize) {
            Ok(r) => r,
            Err(e) => {
                self.log(Level::Warn, &format!("malformed message ({} octets, tag {:?}): {e}: closing", msg.len(), msg.first()));
                return None;
            }
        };
        let resp = match req {
            Request::PeerInfo(p) => self.peer_info(p),
            Request::Initialize { header, kvs, ancestry } => self.initialize(header, kvs, ancestry),
            Request::ImportBlock(b) => self.import(b),
            Request::GetState(h) => self.get_state(&h),
        }?;
        Some(encode_response(&resp))
    }

    fn peer_info(&mut self, p: PeerInfo) -> Option<Response> {
        let features = p.features & SUPPORTED_FEATURES;
        self.log(
            Level::Info,
            &format!(
                "peer {} fuzz v{} features {:#x} (agreed {features:#x}) jam {}.{}.{}",
                String::from_utf8_lossy(&p.app_name),
                p.fuzz_version,
                p.features,
                p.jam_version.major,
                p.jam_version.minor,
                p.jam_version.patch
            ),
        );
        Some(Response::PeerInfo(PeerInfo {
            fuzz_version: 1,
            features,
            jam_version: Version { major: 0, minor: 8, patch: 1 },
            app_version: Version { major: 0, minor: 1, patch: 0 },
            app_name: APP_NAME.as_bytes().to_vec(),
        }))
    }

    fn initialize(&mut self, header: Header, kvs: Kvs, ancestry: Vec<AncestryItem>) -> Option<Response> {
        if self.initialized {
            self.log(Level::Warn, "second Initialize in a session: closing");
            return None;
        }
        let s = match decode_state(self.params, &kvs) {
            Ok(s) => s,
            Err(e) => {
                self.log(Level::Error, &format!("Initialize: the state does not decode: {e}: closing"));
                return None;
            }
        };
        let ours = kvs_of(&s);
        let mut theirs = kvs;
        theirs.sort_by(|a, b| a.0.cmp(&b.0));
        if ours != theirs {
            // M_σ of the decoded σ then differs from M(raw), and the fuzzer sees it at once.
            self.log(Level::Warn, "Initialize: the decoded state does not re-serialize to the given key-values");
        }
        let root = state_root::<Blake2b>(&s);
        let mut h = Vec::new();
        header.encode(&mut h);
        let hash = header_hash::<Blake2b>(&header);
        self.log(
            Level::Info,
            &format!("Initialize: slot {} header {} root {} ({} ancestry items)", header.slot, hex(&hash), hex(&root), ancestry.len()),
        );
        self.initialized = true;
        self.entries = vec![Entry { hash, kvs: ours, ancestors: vec![h] }];
        Some(Response::StateRoot(root))
    }

    fn import(&mut self, b: Block) -> Option<Response> {
        let slot = b.header.slot;
        let hash = header_hash::<Blake2b>(&b.header);
        let Some(par) = self.entries.iter().position(|e| e.hash == b.header.parent) else {
            self.log(Level::Info, &format!("import slot {slot}: unknown parent {}", hex(&b.header.parent)));
            return Some(Response::Error(format!("unknown parent {}", hex(&b.header.parent))));
        };
        let epoch_len = self.params.epoch_len as usize;
        let s = match decode_state(self.params, &self.entries[par].kvs) {
            Ok(s) => s,
            Err(e) => {
                // A state this session serialized itself: not an outcome of the protocol.
                self.log(Level::Error, &format!("import slot {slot}: a held state does not decode: {e}: closing"));
                return None;
            }
        };
        let mut ancestors: Vec<Header> = Vec::with_capacity(self.entries[par].ancestors.len());
        for h in &self.entries[par].ancestors {
            match decode_header(h, epoch_len) {
                Some(h) => ancestors.push(h),
                None => {
                    self.log(Level::Error, &format!("import slot {slot}: a held header does not decode: closing"));
                    return None;
                }
            }
        }
        let mut own = Vec::new();
        b.header.encode(&mut own);
        let t0 = std::time::Instant::now();
        let out = import_block(
            self.params,
            copy_srs(self.srs),
            jam_hash::sha512::Sha512Impl,
            jam_hash::shake::Shake,
            &mut Interp,
            &ancestors,
            s,
            b,
        );
        match out {
            Err(e) => {
                self.log(Level::Info, &format!("import slot {slot}: rejected ({}) in {:.1?}", error_name(&e), t0.elapsed()));
                Some(Response::Error(format!("block import failure: {} error", error_name(&e))))
            }
            Ok((s2, _)) => {
                let root = state_root::<Blake2b>(&s2);
                self.log(Level::Info, &format!("import slot {slot}: ok {} in {:.1?}", hex(&root), t0.elapsed()));
                if self.entries.iter().any(|e| e.hash == hash) {
                    self.log(Level::Debug, &format!("import slot {slot}: already held"));
                    return Some(Response::StateRoot(root));
                }
                // 𝐀 after this block (GP §11.4.1): this header appended, the last 𝖫 kept.
                let mut anc = self.entries[par].ancestors.clone();
                anc.push(own);
                let l = self.params.max_lookup_anchor_age as usize;
                if anc.len() > l {
                    anc.drain(..anc.len() - l);
                }
                self.entries.insert(0, Entry { hash, kvs: kvs_of(&s2), ancestors: anc });
                self.entries.truncate(MAX_ENTRIES);
                Some(Response::StateRoot(root))
            }
        }
    }

    fn get_state(&mut self, h: &Hash) -> Option<Response> {
        match self.entries.iter().find(|e| e.hash == *h) {
            Some(e) => {
                self.log(Level::Info, &format!("GetState {}", hex(h)));
                Some(Response::State(e.kvs.clone()))
            }
            None => {
                self.log(Level::Warn, &format!("GetState for an unknown header {}: closing", hex(h)));
                None
            }
        }
    }
}
