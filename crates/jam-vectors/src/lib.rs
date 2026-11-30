//! Test helpers over the davxy JAM test vectors (`scripts/fetch-vectors.sh`): locating them, a
//! small JSON reader (no dependencies), and building the codec's Rust terms from their JSON.

use jam_codec::{
    AvailabilitySpec, EpochMark, ExtrinsicSpec, Hash, HashDict, HashPair, HashSet, Header,
    ImportSpec, RefineContext, SegmentRoot, Ticket, ValidatorKeys, WorkDigest, WorkError, WorkItem,
    WorkReport, WorkResult,
};
use std::path::PathBuf;

/// The directory of the codec vectors for `chain` (`tiny` or `full`).
pub fn codec_dir(chain: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../vendor/jam-test-vectors");
    assert!(
        root.join("codec").is_dir(),
        "test vectors missing: run scripts/fetch-vectors.sh ({})",
        root.display()
    );
    root.join("codec").join(chain)
}

/// The directory of the STF vectors of suite `suite` (e.g. `authorizations`) for `chain`.
pub fn stf_dir(suite: &str, chain: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../vendor/jam-test-vectors/stf");
    assert!(
        root.join(suite).is_dir(),
        "test vectors missing: run scripts/fetch-vectors.sh ({})",
        root.display()
    );
    root.join(suite).join(chain)
}

/// A JSON value.
#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    /// Parses a JSON document. Numbers must be non-negative integers that fit in a `u64`, which is
    /// all the codec vectors use.
    pub fn parse(s: &str) -> Result<Json, String> {
        let mut p = Parser { s: s.as_bytes(), i: 0 };
        let v = p.value()?;
        p.ws();
        if p.i != p.s.len() {
            return Err(format!("trailing input at {}", p.i));
        }
        Ok(v)
    }

    /// The field `k` of an object.
    pub fn get(&self, k: &str) -> &Json {
        match self {
            Json::Obj(fs) => fs
                .iter()
                .find(|(n, _)| n == k)
                .map(|(_, v)| v)
                .unwrap_or_else(|| panic!("no field {k}")),
            _ => panic!("not an object (looking for {k})"),
        }
    }

    pub fn u64(&self) -> u64 {
        match self {
            Json::Num(n) => *n,
            _ => panic!("not a number: {self:?}"),
        }
    }

    pub fn str(&self) -> &str {
        match self {
            Json::Str(s) => s,
            _ => panic!("not a string: {self:?}"),
        }
    }

    /// A `0x`-prefixed hex string as octets.
    pub fn bytes(&self) -> Vec<u8> {
        let s = self.str().strip_prefix("0x").expect("hex string starts with 0x");
        assert!(s.len() % 2 == 0, "odd-length hex string");
        (0..s.len())
            .step_by(2)
            .map(|k| u8::from_str_radix(&s[k..k + 2], 16).expect("hex digit"))
            .collect()
    }

    pub fn hash(&self) -> Hash {
        self.bytes().try_into().expect("32-octet hash")
    }

    /// The single field of a one-field object, as `(name, value)`: how the vectors write enums.
    pub fn variant(&self) -> (&str, &Json) {
        match self {
            Json::Obj(fs) if fs.len() == 1 => (fs[0].0.as_str(), &fs[0].1),
            _ => panic!("not a one-field object: {self:?}"),
        }
    }
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && self.s[self.i].is_ascii_whitespace() {
            self.i += 1;
        }
    }

    fn eat(&mut self, c: u8) -> Result<(), String> {
        self.ws();
        if self.s.get(self.i) == Some(&c) {
            self.i += 1;
            Ok(())
        } else {
            Err(format!("expected '{}' at {}", c as char, self.i))
        }
    }

    fn lit(&mut self, w: &str, v: Json) -> Result<Json, String> {
        if self.s[self.i..].starts_with(w.as_bytes()) {
            self.i += w.len();
            Ok(v)
        } else {
            Err(format!("bad literal at {}", self.i))
        }
    }

    fn value(&mut self) -> Result<Json, String> {
        self.ws();
        match self.s.get(self.i).copied() {
            Some(b'{') => {
                self.i += 1;
                let mut fs = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b'}') {
                    self.i += 1;
                    return Ok(Json::Obj(fs));
                }
                loop {
                    self.ws();
                    let k = self.string()?;
                    self.eat(b':')?;
                    fs.push((k, self.value()?));
                    self.ws();
                    match self.s.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            return Ok(Json::Obj(fs));
                        }
                        _ => return Err(format!("expected ',' or '}}' at {}", self.i)),
                    }
                }
            }
            Some(b'[') => {
                self.i += 1;
                let mut xs = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b']') {
                    self.i += 1;
                    return Ok(Json::Arr(xs));
                }
                loop {
                    xs.push(self.value()?);
                    self.ws();
                    match self.s.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(Json::Arr(xs));
                        }
                        _ => return Err(format!("expected ',' or ']' at {}", self.i)),
                    }
                }
            }
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b'n') => self.lit("null", Json::Null),
            Some(b't') => self.lit("true", Json::Bool(true)),
            Some(b'f') => self.lit("false", Json::Bool(false)),
            Some(c) if c.is_ascii_digit() => {
                let start = self.i;
                while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
                    self.i += 1;
                }
                let t = std::str::from_utf8(&self.s[start..self.i]).unwrap();
                t.parse().map(Json::Num).map_err(|e| format!("number {t}: {e}"))
            }
            _ => Err(format!("unexpected input at {}", self.i)),
        }
    }

    /// A string without escapes (the vectors use none).
    fn string(&mut self) -> Result<String, String> {
        self.eat(b'"')?;
        let start = self.i;
        while self.i < self.s.len() && self.s[self.i] != b'"' {
            if self.s[self.i] == b'\\' {
                return Err(format!("escape in string at {}", self.i));
            }
            self.i += 1;
        }
        let t = String::from_utf8(self.s[start..self.i].to_vec()).map_err(|e| e.to_string())?;
        self.eat(b'"')?;
        Ok(t)
    }
}

/// A set of hashes from a JSON array, which must be strictly ascending.
pub fn hash_set(j: &Json) -> HashSet {
    let Json::Arr(xs) = j else { panic!("not an array: {j:?}") };
    HashSet::from_sorted(xs.iter().map(Json::hash).collect()).expect("set strictly ascending")
}

/// A refinement context from its JSON.
pub fn refine_context(j: &Json) -> RefineContext {
    RefineContext {
        anchor_hash: j.get("anchor").hash(),
        anchor_slot: j.get("anchor_slot").u64().try_into().expect("slot fits u32"),
        anchor_state_root: j.get("state_root").hash(),
        anchor_acc_out_log: j.get("beefy_root").hash(),
        lookup_anchor_hash: j.get("lookup_anchor").hash(),
        lookup_anchor_slot: j.get("lookup_anchor_slot").u64().try_into().expect("slot fits u32"),
        lookup_anchor_state_root: j.get("lookup_anchor_state_root").hash(),
        prerequisites: hash_set(j.get("prerequisites")),
    }
}

pub fn arr(j: &Json) -> &[Json] {
    match j {
        Json::Arr(xs) => xs,
        _ => panic!("not an array: {j:?}"),
    }
}

/// A work item from its JSON. The vectors give imported segments by segment root (`tree_root`).
pub fn work_item(j: &Json) -> WorkItem {
    WorkItem {
        service: j.get("service").u64().try_into().expect("service fits u32"),
        code_hash: j.get("code_hash").hash(),
        payload: j.get("payload").bytes(),
        refine_gas_limit: j.get("refine_gas_limit").u64(),
        accumulate_gas_limit: j.get("accumulate_gas_limit").u64(),
        export_count: j.get("export_count").u64().try_into().expect("export count fits u16"),
        import_segments: arr(j.get("import_segments"))
            .iter()
            .map(|s| ImportSpec {
                root: SegmentRoot::Root(s.get("tree_root").hash()),
                index: s.get("index").u64().try_into().expect("index fits u16"),
            })
            .collect(),
        extrinsics: arr(j.get("extrinsic"))
            .iter()
            .map(|x| ExtrinsicSpec {
                hash: x.get("hash").hash(),
                len: x.get("len").u64().try_into().expect("length fits u32"),
            })
            .collect(),
    }
}

/// A work result from its JSON: `{"ok": "0x…"}` or `{"<error>": null}`.
pub fn work_result(j: &Json) -> WorkResult {
    match j.variant() {
        ("ok", o) => WorkResult::Ok(o.bytes()),
        ("out_of_gas", _) => WorkResult::Err(WorkError::OutOfGas),
        ("panic", _) => WorkResult::Err(WorkError::Panic),
        ("bad_exports", _) => WorkResult::Err(WorkError::BadExports),
        ("output_oversize" | "oversize", _) => WorkResult::Err(WorkError::Oversize),
        ("bad_code", _) => WorkResult::Err(WorkError::Bad),
        ("code_oversize", _) => WorkResult::Err(WorkError::Big),
        (v, _) => panic!("unknown work result {v}"),
    }
}

/// A work digest from its JSON (the vectors call it a work result).
pub fn work_digest(j: &Json) -> WorkDigest {
    let load = j.get("refine_load");
    WorkDigest {
        service: j.get("service_id").u64().try_into().expect("service id fits u32"),
        code_hash: j.get("code_hash").hash(),
        payload_hash: j.get("payload_hash").hash(),
        gas_limit: j.get("accumulate_gas").u64(),
        result: work_result(j.get("result")),
        gas_used: load.get("gas_used").u64(),
        import_count: load.get("imports").u64(),
        extrinsic_count: load.get("extrinsic_count").u64(),
        extrinsic_size: load.get("extrinsic_size").u64(),
        export_count: load.get("exports").u64(),
    }
}

/// An availability specification from its JSON.
pub fn availability_spec(j: &Json) -> AvailabilitySpec {
    AvailabilitySpec {
        package_hash: j.get("hash").hash(),
        bundle_length: j.get("length").u64().try_into().expect("length fits u32"),
        erasure_root: j.get("erasure_root").hash(),
        erasure_shards: j.get("erasure_shards").u64().try_into().expect("shards fit u16"),
        segment_root: j.get("exports_root").hash(),
        segment_count: j.get("exports_count").u64().try_into().expect("count fits u16"),
    }
}

/// A work report from its JSON; the segment-root lookup must be in strictly ascending key order.
pub fn work_report(j: &Json) -> WorkReport {
    let lookup: Vec<HashPair> = arr(j.get("segment_root_lookup"))
        .iter()
        .map(|e| HashPair {
            key: e.get("work_package_hash").hash(),
            value: e.get("segment_tree_root").hash(),
        })
        .collect();
    WorkReport {
        spec: availability_spec(j.get("package_spec")),
        context: refine_context(j.get("context")),
        core: j.get("core_index").u64().try_into().expect("core fits u16"),
        authorizer_hash: j.get("authorizer_hash").hash(),
        auth_gas_used: j.get("auth_gas_used").u64(),
        auth_trace: j.get("auth_output").bytes(),
        segment_root_lookup: HashDict::from_sorted(lookup).expect("lookup keys strictly ascending"),
        digests: arr(j.get("results")).iter().map(work_digest).collect(),
    }
}

/// A header from its JSON.
pub fn header(j: &Json) -> Header {
    let sig = |k: &str| -> [u8; 96] { j.get(k).bytes().try_into().expect("96-octet signature") };
    let epoch_mark = match j.get("epoch_mark") {
        Json::Null => None,
        m => Some(EpochMark {
            entropy: m.get("entropy").hash(),
            tickets_entropy: m.get("tickets_entropy").hash(),
            validators: arr(m.get("validators"))
                .iter()
                .map(|v| ValidatorKeys {
                    bandersnatch: v.get("bandersnatch").hash(),
                    ed25519: v.get("ed25519").hash(),
                })
                .collect(),
        }),
    };
    let winners_mark = match j.get("tickets_mark") {
        Json::Null => None,
        ts => Some(
            arr(ts)
                .iter()
                .map(|t| Ticket {
                    id: t.get("id").hash(),
                    attempt: t.get("attempt").u64().try_into().expect("attempt fits u8"),
                })
                .collect(),
        ),
    };
    Header {
        parent: j.get("parent").hash(),
        prior_state_root: j.get("parent_state_root").hash(),
        extrinsic_hash: j.get("extrinsic_hash").hash(),
        slot: j.get("slot").u64().try_into().expect("slot fits u32"),
        epoch_mark,
        winners_mark,
        offenders_mark: arr(j.get("offenders_mark")).iter().map(Json::hash).collect(),
        author_index: j.get("author_index").u64().try_into().expect("index fits u16"),
        vrf_sig: sig("entropy_source"),
        seal_sig: sig("seal"),
    }
}
