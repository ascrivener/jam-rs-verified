//! The serialization codec of the Gray Paper v0.8.1, Appendix C, written in the subset of Rust
//! that Aeneas translates. Each function is proved equal to its jam-lean definition in
//! `lean/Refines/JamCodec.lean`.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, output appended to a `&mut Vec<u8>`.

/// $\mathcal{E}_l$ (GP (C), fixed-length integer encoding): appends the `l` low octets of `x`,
/// little-endian. For `l > 8` the extra octets are 0, as $x < 2^{64}$.
///
/// Refines `JAM.Codec.fixed l x` (= `PVM.Num.encodeLE l x`).
pub fn encode_fixed(l: usize, x: u64, out: &mut Vec<u8>) {
    let mut v = x;
    let mut i = 0;
    while i < l {
        out.push((v & 0xff) as u8);
        v >>= 8;
        i += 1;
    }
}

/// $\mathcal{E}$ (GP (C), general natural-number serialization) on $\mathbb{N}_{2^{64}}$: appends
/// $[2^8 - 2^{8-l} + \lfloor x / 2^{8l} \rfloor] \frown \mathcal{E}_l(x \bmod 2^{8l})$ for the `l < 8` with
/// $2^{7l} \le x < 2^{7(l+1)}$ (`l = 0` for `x = 0`), or $[255] \frown \mathcal{E}_8(x)$ if $x \ge 2^{56}$.
///
/// Refines `JAM.Codec.nat x` (= `PVM.Blob.encodeNat x`).
pub fn encode_nat(x: u64, out: &mut Vec<u8>) {
    let mut l: usize = 0;
    while l < 8 && x >= (1u64 << (7 * (l + 1))) {
        l += 1;
    }
    if l == 8 {
        out.push(0xff);
        encode_fixed(8, x, out);
    } else {
        let prefix = (256u64 - (256u64 >> l)) + (x >> (8 * l));
        out.push(prefix as u8);
        encode_fixed(l, x & ((1u64 << (8 * l)) - 1), out);
    }
}

/// $\mathcal{E}(\updownarrow b)$ for an octet string (GP (C), discriminator encoding): the length, then
/// the octets.
///
/// Refines `JAM.Codec.var b`.
pub fn encode_var(b: &[u8], out: &mut Vec<u8>) {
    encode_nat(b.len() as u64, out);
    out.extend_from_slice(b);
}

/// A type with a serialization: the element type `T` of $\mathcal{E}([x_0, x_1, \dots])$.
pub trait Encode {
    /// Appends the encoding of `self` to `out`.
    fn encode(&self, out: &mut Vec<u8>);
}

/// $\mathcal{E}([x_0, x_1, \dots]) = \mathcal{E}(x_0) \frown \mathcal{E}(x_1) \frown \dots$ (GP (C), sequence
/// encoding, no length prefix).
///
/// Refines `JAM.Codec.seq e xs` when `T::encode` refines `e`.
pub fn encode_seq<T: Encode>(xs: &[T], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < xs.len() {
        xs[i].encode(out);
        i += 1;
    }
}

/// $\mathcal{E}(\updownarrow[x_0, x_1, \dots])$: the length, then the sequence.
///
/// Refines `JAM.Codec.varSeq e xs` when `T::encode` refines `e`.
pub fn encode_var_seq<T: Encode>(xs: &[T], out: &mut Vec<u8>) {
    encode_nat(xs.len() as u64, out);
    encode_seq(xs, out);
}

/// $\mathcal{E}_4$ on `u32`, the fixed-width encoding of a 32-bit natural.
impl Encode for u32 {
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(4, *self as u64, out)
    }
}

/// The number of leading one bits of an octet (0 to 8).
pub fn leading_ones(b: u8) -> usize {
    let mut l: usize = 0;
    while l < 8 && (b >> (7 - l)) & 1 == 1 {
        l += 1;
    }
    l
}

/// $\mathcal{E}_n^{-1}$: the little-endian value of `bs[pos .. pos + n]`, for `n <= 8`. The caller
/// ensures `pos + n <= bs.len()`.
pub fn decode_le(bs: &[u8], pos: usize, n: usize) -> u64 {
    let mut x: u64 = 0;
    let mut i = n;
    while i > 0 {
        i -= 1;
        x = x * 256 + bs[pos + i] as u64;
    }
    x
}

/// Whether `a` equals `bs[pos .. pos + a.len()]`. The caller ensures `pos + a.len() <= bs.len()`.
fn eq_at(a: &[u8], bs: &[u8], pos: usize) -> bool {
    let mut i = 0;
    while i < a.len() {
        if a[i] != bs[pos + i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The value encoded by the first octet `b = bs[pos]`, which has `l` leading ones, and the octets
/// after it: $\mathcal{E}_8^{-1}$ of the next 8 if `l = 8`, else
/// $(b - (2^8 - 2^{8-l})) \cdot 2^{8l} + \mathcal{E}_l^{-1}$ of the next `l`. The caller ensures the
/// octets are in bounds.
fn nat_value(bs: &[u8], pos: usize, b: u8, l: usize) -> u64 {
    if l == 8 {
        decode_le(bs, pos + 1, 8)
    } else {
        (b as u64 - (256 - (256u64 >> l))) * (1u64 << (8 * l)) + decode_le(bs, pos + 1, l)
    }
}

/// $\mathcal{E}^{-1}$ at offset `pos`: the `x` whose encoding $\mathcal{E}(x)$ starts at `bs[pos]`, and the
/// offset just after it. Only canonical encodings are accepted (the paper requires the octets to
/// *be* $\mathcal{E}(x)$), so `x` is re-encoded and compared.
///
/// Refines `PVM.Blob.decodeNat? bs pos`.
pub fn decode_nat(bs: &[u8], pos: usize) -> Option<(u64, usize)> {
    if pos >= bs.len() {
        return None;
    }
    let b = bs[pos];
    let l = leading_ones(b);
    let n = if l == 8 { 8 } else { l };
    if bs.len() - pos - 1 < n {
        return None;
    }
    let x = nat_value(bs, pos, b, l);
    let mut enc = Vec::new();
    encode_nat(x, &mut enc);
    // Either check alone rejects exactly the non-canonical inputs (docs/jam-codec.md, Mutation
    // testing); both are kept, as written in the paper's terms: re-encode and compare.
    if enc.len() != n + 1 || !eq_at(&enc, bs, pos) {
        return None;
    }
    Some((x, pos + 1 + n))
}

/// A 32-octet hash $\mathbb{H}$.
pub type Hash = [u8; 32];

/// Appends a hash: $\mathcal{E}(h) = h$ for an octet sequence (GP (C), trivial encodings).
pub fn encode_hash(h: &Hash, out: &mut Vec<u8>) {
    out.extend_from_slice(h);
}

/// A hash as a sequence element: $\mathcal{E}(h) = h$.
impl Encode for Hash {
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(self, out)
    }
}

/// Whether hash `a` is before hash `b` in lexicographic order.
fn hash_lt(a: &Hash, b: &Hash) -> bool {
    let mut i = 0;
    while i < 32 {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

/// Whether the hashes are strictly ascending.
fn strictly_ascending(v: &[Hash]) -> bool {
    let mut i = 1;
    while i < v.len() {
        if !hash_lt(&v[i - 1], &v[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// A set of hashes $[\![\mathbb{H}]\!]$, held in strictly ascending order. The field is private: a set
/// is built only by [`HashSet::from_sorted`], which checks the order, or by [`HashSet::empty`].
pub struct HashSet(Vec<Hash>);

impl HashSet {
    /// The empty set.
    pub fn empty() -> HashSet {
        HashSet(Vec::new())
    }

    /// The set of the given hashes, if they are strictly ascending.
    pub fn from_sorted(v: Vec<Hash>) -> Option<HashSet> {
        if strictly_ascending(&v) {
            Some(HashSet(v))
        } else {
            None
        }
    }

    /// The elements, in ascending order.
    pub fn as_slice(&self) -> &[Hash] {
        &self.0
    }
}

/// One entry $k \mapsto v$ of a dictionary of hashes.
pub struct HashPair {
    pub key: Hash,
    pub value: Hash,
}

impl Encode for HashPair {
    /// $\mathcal{E}(k) \frown \mathcal{E}(v)$ (GP (C), dictionary encoding).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.key, out);
        encode_hash(&self.value, out);
    }
}

/// Whether the entries' keys are strictly ascending.
fn keys_strictly_ascending(v: &[HashPair]) -> bool {
    let mut i = 1;
    while i < v.len() {
        if !hash_lt(&v[i - 1].key, &v[i].key) {
            return false;
        }
        i += 1;
    }
    true
}

/// A dictionary of hashes $\mathbb{H} \to \mathbb{H}$, held in strictly ascending key order. The field is
/// private: a dictionary is built only by [`HashDict::from_sorted`], which checks the order, or by
/// [`HashDict::empty`].
pub struct HashDict(Vec<HashPair>);

impl HashDict {
    /// The empty dictionary.
    pub fn empty() -> HashDict {
        HashDict(Vec::new())
    }

    /// The dictionary of the given entries, if their keys are strictly ascending.
    pub fn from_sorted(v: Vec<HashPair>) -> Option<HashDict> {
        if keys_strictly_ascending(&v) {
            Some(HashDict(v))
        } else {
            None
        }
    }

    /// The entries, in ascending key order.
    pub fn as_slice(&self) -> &[HashPair] {
        &self.0
    }
}

/// The refinement context $\mathbb{C}$ (GP eq. `workcontext`).
pub struct RefineContext {
    /// $a$, the anchor header hash.
    pub anchor_hash: Hash,
    /// $n$, the anchor timeslot.
    pub anchor_slot: u32,
    /// $s$, the anchor posterior state root.
    pub anchor_state_root: Hash,
    /// $b$, the anchor accumulation-output-log super-peak.
    pub anchor_acc_out_log: Hash,
    /// $l$, the lookup-anchor header hash.
    pub lookup_anchor_hash: Hash,
    /// $t$, the lookup-anchor timeslot.
    pub lookup_anchor_slot: u32,
    /// $r$, the lookup-anchor posterior state root.
    pub lookup_anchor_state_root: Hash,
    /// $\mathbf{p}$, the prerequisite work-package hashes.
    pub prerequisites: HashSet,
}

impl Encode for RefineContext {
    /// $\mathcal{E}$ of a refinement context (GP Appendix C): $a \frown \mathcal{E}_4(n) \frown s \frown b \frown l
    /// \frown \mathcal{E}_4(t) \frown r \frown \mathcal{E}(\updownarrow \mathbf{p})$, the set in ascending order.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.anchor_hash, out);
        encode_fixed(4, self.anchor_slot as u64, out);
        encode_hash(&self.anchor_state_root, out);
        encode_hash(&self.anchor_acc_out_log, out);
        encode_hash(&self.lookup_anchor_hash, out);
        encode_fixed(4, self.lookup_anchor_slot as u64, out);
        encode_hash(&self.lookup_anchor_state_root, out);
        encode_var_seq(&self.prerequisites.0, out);
    }
}

/// An imported segment's root (GP eq. `workitem`): a segment root $h \in \mathbb{H}$, or a work-package
/// hash $h^\boxplus$ standing for that package's segment root.
pub enum SegmentRoot {
    Root(Hash),
    Package(Hash),
}

/// An imported segment $(h, i)$: its root and its index.
///
/// The paper bounds the index by $2^{15}$ (the top bit of $\mathcal{E}_2$ tells a segment root from a
/// work-package hash); the field is a `u16`, so that bound is not enforced by the type. The encoder
/// is proved for every `u16`, and agrees with jam-lean there, whose $\mathcal{E}_2$ also keeps only the
/// low 16 bits: an index of $2^{15}$ or more is not a valid GP import, and its encoding reads back as
/// the other kind of root. The decoder, when written, rejects such encodings.
pub struct ImportSpec {
    pub root: SegmentRoot,
    pub index: u16,
}

impl Encode for ImportSpec {
    /// $I((h, i))$ (GP Appendix C): $h \frown \mathcal{E}_2(i)$ for a segment root, $r \frown \mathcal{E}_2(i + 2^{15})$
    /// for a work-package hash $r^\boxplus$.
    fn encode(&self, out: &mut Vec<u8>) {
        match &self.root {
            SegmentRoot::Root(h) => {
                encode_hash(h, out);
                encode_fixed(2, self.index as u64, out);
            }
            SegmentRoot::Package(r) => {
                encode_hash(r, out);
                encode_fixed(2, self.index as u64 + 32768, out);
            }
        }
    }
}

/// An extrinsic reference $(h, l)$ of a work item: its hash and length.
pub struct ExtrinsicSpec {
    pub hash: Hash,
    pub len: u32,
}

impl Encode for ExtrinsicSpec {
    /// $h \frown \mathcal{E}_4(l)$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.hash, out);
        encode_fixed(4, self.len as u64, out);
    }
}

/// A work item $\mathbb{W}$ (GP eq. `workitem`).
pub struct WorkItem {
    /// $s$, the service.
    pub service: u32,
    /// $c$, the service's code hash.
    pub code_hash: Hash,
    /// $\mathbf{y}$, the payload.
    pub payload: Vec<u8>,
    /// $g$, the refine gas limit.
    pub refine_gas_limit: u64,
    /// $a$, the accumulate gas limit.
    pub accumulate_gas_limit: u64,
    /// $e$, the number of exported segments.
    pub export_count: u16,
    /// $\mathbf{i}$, the imported segments.
    pub import_segments: Vec<ImportSpec>,
    /// $\mathbf{x}$, the extrinsics.
    pub extrinsics: Vec<ExtrinsicSpec>,
}

impl Encode for WorkItem {
    /// $\mathcal{E}$ of a work item (GP Appendix C): $\mathcal{E}_4(s) \frown c \frown \mathcal{E}_8(g) \frown \mathcal{E}_8(a)
    /// \frown \mathcal{E}_2(e) \frown \mathcal{E}(\updownarrow \mathbf{y}) \frown \mathcal{E}(\updownarrow I(\mathbf{i})) \frown
    /// \mathcal{E}(\updownarrow \mathbf{x})$.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(4, self.service as u64, out);
        encode_hash(&self.code_hash, out);
        encode_fixed(8, self.refine_gas_limit, out);
        encode_fixed(8, self.accumulate_gas_limit, out);
        encode_fixed(2, self.export_count as u64, out);
        encode_var(&self.payload, out);
        encode_var_seq(&self.import_segments, out);
        encode_var_seq(&self.extrinsics, out);
    }
}

/// An availability specification $\mathbb{Y}$ (GP eq. `avspec`).
pub struct AvailabilitySpec {
    /// $p$, the work-package hash.
    pub package_hash: Hash,
    /// $l$, the auditable bundle length.
    pub bundle_length: u32,
    /// $u$, the erasure root.
    pub erasure_root: Hash,
    /// The number of erasure-coded shards.
    pub erasure_shards: u16,
    /// $e$, the segment root.
    pub segment_root: Hash,
    /// $n$, the segment count.
    pub segment_count: u16,
}

impl Encode for AvailabilitySpec {
    /// $\mathcal{E}$ of an availability specification (GP Appendix C): $p \frown \mathcal{E}_4(l) \frown u \frown
    /// \mathcal{E}_2(\text{shards}) \frown e \frown \mathcal{E}_2(n)$.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.package_hash, out);
        encode_fixed(4, self.bundle_length as u64, out);
        encode_hash(&self.erasure_root, out);
        encode_fixed(2, self.erasure_shards as u64, out);
        encode_hash(&self.segment_root, out);
        encode_fixed(2, self.segment_count as u64, out);
    }
}

/// The error outcomes of refinement $\mathbb{E}$ (GP eq. `workerror`): $\infty$, panic, bad exports,
/// oversize, BAD, BIG.
pub enum WorkError {
    OutOfGas,
    Panic,
    BadExports,
    Oversize,
    Bad,
    Big,
}

/// A work result $\mathbb{B} \cup \mathbb{E}$: the output octets, or an error.
pub enum WorkResult {
    Ok(Vec<u8>),
    Err(WorkError),
}

impl Encode for WorkResult {
    /// $\mathcal{E}$ of a work result (GP Appendix C, `O`): $0 \frown \mathcal{E}(\updownarrow o)$ for output `o`,
    /// otherwise the error's discriminator 1 to 6.
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            WorkResult::Ok(o) => {
                encode_nat(0, out);
                encode_var(o, out);
            }
            WorkResult::Err(WorkError::OutOfGas) => encode_nat(1, out),
            WorkResult::Err(WorkError::Panic) => encode_nat(2, out),
            WorkResult::Err(WorkError::BadExports) => encode_nat(3, out),
            WorkResult::Err(WorkError::Oversize) => encode_nat(4, out),
            WorkResult::Err(WorkError::Bad) => encode_nat(5, out),
            WorkResult::Err(WorkError::Big) => encode_nat(6, out),
        }
    }
}

/// A work digest $\mathbb{D}$ (GP eq. `workdigest`).
pub struct WorkDigest {
    /// $s$, the service.
    pub service: u32,
    /// $c$, the code hash.
    pub code_hash: Hash,
    /// $y$, the payload hash.
    pub payload_hash: Hash,
    /// $g$, the accumulate gas limit.
    pub gas_limit: u64,
    /// $\mathbf{l}$, the result.
    pub result: WorkResult,
    /// $u$, gas used in refine.
    pub gas_used: u64,
    /// $i$, segments imported.
    pub import_count: u64,
    /// $x$, extrinsics used.
    pub extrinsic_count: u64,
    /// $z$, total extrinsic size.
    pub extrinsic_size: u64,
    /// $e$, segments exported.
    pub export_count: u64,
}

impl Encode for WorkDigest {
    /// $\mathcal{E}$ of a work digest (GP Appendix C): $\mathcal{E}_4(s) \frown c \frown y \frown \mathcal{E}_8(g) \frown
    /// O(\mathbf{l}) \frown \mathcal{E}(u) \frown \mathcal{E}(i) \frown \mathcal{E}(x) \frown \mathcal{E}(z) \frown \mathcal{E}(e)$.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(4, self.service as u64, out);
        encode_hash(&self.code_hash, out);
        encode_hash(&self.payload_hash, out);
        encode_fixed(8, self.gas_limit, out);
        self.result.encode(out);
        encode_nat(self.gas_used, out);
        encode_nat(self.import_count, out);
        encode_nat(self.extrinsic_count, out);
        encode_nat(self.extrinsic_size, out);
        encode_nat(self.export_count, out);
    }
}

/// A work report $\mathbb{R}$ (GP v0.8.1 eq. `workreport`).
pub struct WorkReport {
    /// $\mathbf{s}$, the availability specification.
    pub spec: AvailabilitySpec,
    /// $\mathbf{c}$, the refinement context.
    pub context: RefineContext,
    /// $c$, the core index.
    pub core: u16,
    /// $a$, the authorizer hash.
    pub authorizer_hash: Hash,
    /// $g$, gas used by is-authorized.
    pub auth_gas_used: u64,
    /// $\mathbf{t}$, the authorizer trace.
    pub auth_trace: Vec<u8>,
    /// $\mathbf{l}$, the segment-root lookup dictionary.
    pub segment_root_lookup: HashDict,
    /// $\mathbf{d}$, the work digests.
    pub digests: Vec<WorkDigest>,
}

impl Encode for WorkReport {
    /// $\mathcal{E}$ of a work report (GP Appendix C): $\mathcal{E}(\mathbf{s}) \frown \mathcal{E}(\mathbf{c}) \frown \mathcal{E}(c)
    /// \frown a \frown \mathcal{E}(g) \frown \mathcal{E}(\updownarrow \mathbf{t}) \frown \mathcal{E}(\updownarrow \mathbf{l}) \frown
    /// \mathcal{E}(\updownarrow \mathbf{d})$.
    fn encode(&self, out: &mut Vec<u8>) {
        self.spec.encode(out);
        self.context.encode(out);
        encode_nat(self.core as u64, out);
        encode_hash(&self.authorizer_hash, out);
        encode_nat(self.auth_gas_used, out);
        encode_var(&self.auth_trace, out);
        encode_var_seq(&self.segment_root_lookup.0, out);
        encode_var_seq(&self.digests, out);
    }
}

/// Appends an Ed25519 signature: $\mathcal{E}(s) = s$ (64 octets).
pub fn encode_signature(s: &[u8; 64], out: &mut Vec<u8>) {
    out.extend_from_slice(s);
}

/// Octet `k` of $\mathcal{E}$ of a bit sequence: bit $i$ is `bs[8k + i]`, false past the end.
/// Requires `8 * k <= bs.len()`.
fn bits_octet(bs: &[bool], k: usize) -> u8 {
    let base = 8 * k;
    let rem = bs.len() - base;
    let mut acc: u8 = 0;
    let mut w: u8 = 1;
    let mut i = 0;
    while i < 8 {
        if i < rem && bs[base + i] {
            acc += w;
        }
        if i < 7 {
            w *= 2;
        }
        i += 1;
    }
    acc
}

/// Appends $\mathcal{E}$ of a bit sequence (GP Appendix C, jam-lean `Codec.bits`):
/// $\lceil |bs| / 8 \rceil$ octets, each packing eight bits least significant first.
pub fn encode_bits(bs: &[bool], out: &mut Vec<u8>) {
    let n = bs.len() / 8 + if bs.len() % 8 == 0 { 0 } else { 1 };
    let mut k = 0;
    while k < n {
        out.push(bits_octet(bs, k));
        k += 1;
    }
}

/// A validator signature $(v, s)$ in a guarantee's credential $\mathbf{a}$ (GP v0.8.1 eq. 5.7).
pub struct Credential {
    /// $v$, the validator index.
    pub validator: u16,
    /// $s$, the Ed25519 signature.
    pub signature: [u8; 64],
}

impl Encode for Credential {
    /// $\mathcal{E}_2(v) \frown s$.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(2, self.validator as u64, out);
        encode_signature(&self.signature, out);
    }
}

/// A guarantee $(r, t, \mathbf{a})$ (GP v0.8.1 eq. `guaranteesextrinsic`; jam-lean `Guarantee`).
pub struct Guarantee {
    /// $r$, the work report.
    pub report: WorkReport,
    /// $t$, the timeslot.
    pub slot: u32,
    /// $\mathbf{a}$, the credential.
    pub credential: Vec<Credential>,
}

impl Encode for Guarantee {
    /// $\mathcal{E}(r, \mathcal{E}_4(t), \updownarrow[(\mathcal{E}_2(v), s)])$ (GP v0.8.1 Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        self.report.encode(out);
        encode_fixed(4, self.slot as u64, out);
        encode_var_seq(&self.credential, out);
    }
}

/// An assurance $(f, v, s)$ (GP v0.8.1 eq. `xtassurances`; jam-lean `Assurance`).
pub struct Assurance {
    /// $f$, the availability bit field.
    pub bitfield: Vec<bool>,
    /// $v$, the assurer's validator index.
    pub assurer: u16,
    /// $s$, the Ed25519 signature.
    pub signature: [u8; 64],
}

impl Encode for Assurance {
    /// $f \frown \mathcal{E}_2(v) \frown s$ (an element of $\mathcal{E}_A$, GP v0.8.1 Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_bits(&self.bitfield, out);
        encode_fixed(2, self.assurer as u64, out);
        encode_signature(&self.signature, out);
    }
}

/// An availability assignment $(g, t)$ (GP eq. `reportingstate`; jam-lean `AvailAssignment`).
pub struct AvailAssignment {
    /// $g$, the guarantee.
    pub guarantee: Guarantee,
    /// $t$, the timeslot at which it was reported.
    pub time: u32,
}

impl Encode for AvailAssignment {
    /// $\mathcal{E}(g) \frown \mathcal{E}_4(t)$ (an entry of $\rho$'s serialization).
    fn encode(&self, out: &mut Vec<u8>) {
        self.guarantee.encode(out);
        encode_fixed(4, self.time as u64, out);
    }
}


/// An entry of the tickets extrinsic $\mathbf{E}_T$ (GP eq. `ticketsextrinsic`): the entry index and
/// the Bandersnatch ring proof.
pub struct TicketProof {
    /// $e$, the entry index.
    pub attempt: u8,
    /// $p$, the ring VRF proof.
    pub proof: [u8; 784],
}

/// A judgment $(v, i, s)$ of the disputes extrinsic (GP eq. `disputesextrinsics`): validity, judge
/// index, signature.
pub struct Judgment {
    pub valid: bool,
    pub index: u16,
    pub signature: [u8; 64],
}

/// A verdict $(r, a, \mathbf{j})$: report hash, epoch index, judgments.
pub struct Verdict {
    pub target: Hash,
    pub age: u32,
    pub votes: Vec<Judgment>,
}

/// A culprit $(r, f, s)$: report hash, offender's Ed25519 key, signature.
pub struct Culprit {
    pub target: Hash,
    pub key: Hash,
    pub signature: [u8; 64],
}

/// A fault $(r, v, f, s)$: report hash, validity, offender's Ed25519 key, signature.
pub struct Fault {
    pub target: Hash,
    pub valid: bool,
    pub key: Hash,
    pub signature: [u8; 64],
}

/// The disputes extrinsic $\mathbf{E}_D = (\mathbf{E}_V, \mathbf{E}_C, \mathbf{E}_F)$.
pub struct Disputes {
    pub verdicts: Vec<Verdict>,
    pub culprits: Vec<Culprit>,
    pub faults: Vec<Fault>,
}

/// A validator's keys in the epoch marker: Bandersnatch and Ed25519.
#[derive(Clone, Copy)]
pub struct ValidatorKeys {
    pub bandersnatch: Hash,
    pub ed25519: Hash,
}

impl Encode for ValidatorKeys {
    /// $b \frown e$.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.bandersnatch, out);
        encode_hash(&self.ed25519, out);
    }
}

/// The epoch marker $\mathbf{H}_E$ (GP eq. `epochmarker`).
pub struct EpochMark {
    /// $\eta_0$, the entropy accumulator.
    pub entropy: Hash,
    /// $\eta_1$.
    pub tickets_entropy: Hash,
    /// $\mathbf{k}$, the next epoch's validators' keys.
    pub validators: Vec<ValidatorKeys>,
}

/// A Safrole ticket $\mathbb{T} = (y, e)$ (GP eq. `ticket`).
#[derive(Clone, Copy)]
pub struct Ticket {
    /// $y$, the ticket identifier.
    pub id: Hash,
    /// $e$, the entry index.
    pub attempt: u8,
}

impl Encode for Ticket {
    /// $\mathcal{E}(t) = y \frown \mathcal{E}_1(e)$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.id, out);
        encode_fixed(1, self.attempt as u64, out);
    }
}

/// A Bandersnatch signature (96 octets).
pub type BsSignature = [u8; 96];

/// The header $\mathbf{H}$ (GP eq. `header`).
pub struct Header {
    /// $\mathbf{H}_P$, the parent header hash.
    pub parent: Hash,
    /// $\mathbf{H}_R$, the prior state root.
    pub prior_state_root: Hash,
    /// $\mathbf{H}_X$, the extrinsic hash.
    pub extrinsic_hash: Hash,
    /// $\mathbf{H}_T$, the timeslot.
    pub slot: u32,
    /// $\mathbf{H}_E$, the epoch marker.
    pub epoch_mark: Option<EpochMark>,
    /// $\mathbf{H}_W$, the winning-tickets marker.
    pub winners_mark: Option<Vec<Ticket>>,
    /// $\mathbf{H}_O$, the offenders marker (Ed25519 keys).
    pub offenders_mark: Vec<Hash>,
    /// $\mathbf{H}_I$, the block author's index.
    pub author_index: u16,
    /// $\mathbf{H}_V$, the entropy-yielding VRF signature.
    pub vrf_sig: BsSignature,
    /// $\mathbf{H}_S$, the block seal.
    pub seal_sig: BsSignature,
}

/// $\mathcal{E}_E(\mathbf{H}_E)$ (GP Appendix C): 0 for no marker, otherwise
/// $\mathcal{E}(1) \frown \eta_0 \frown \eta_1 \frown \mathcal{E}(\updownarrow \mathbf{k})$.
pub fn encode_epoch_mark(m: &Option<EpochMark>, out: &mut Vec<u8>) {
    match m {
        None => encode_nat(0, out),
        Some(m) => {
            encode_nat(1, out);
            encode_hash(&m.entropy, out);
            encode_hash(&m.tickets_entropy, out);
            encode_var_seq(&m.validators, out);
        }
    }
}

/// $\mathcal{E}(¿\mathbf{H}_W)$ (GP Appendix C): 0 for no marker, otherwise 1 then the tickets.
pub fn encode_winners_mark(w: &Option<Vec<Ticket>>, out: &mut Vec<u8>) {
    match w {
        None => out.push(0),
        Some(ts) => {
            out.push(1);
            encode_seq(ts, out);
        }
    }
}

impl Header {
    /// $\mathcal{E}_U(\mathbf{H})$, the unsigned header (GP Appendix C).
    pub fn encode_unsigned(&self, out: &mut Vec<u8>) {
        encode_hash(&self.parent, out);
        encode_hash(&self.prior_state_root, out);
        encode_hash(&self.extrinsic_hash, out);
        encode_fixed(4, self.slot as u64, out);
        encode_epoch_mark(&self.epoch_mark, out);
        encode_winners_mark(&self.winners_mark, out);
        encode_fixed(2, self.author_index as u64, out);
        out.extend_from_slice(&self.vrf_sig);
        encode_var_seq(&self.offenders_mark, out);
    }
}

impl Encode for Header {
    /// $\mathcal{E}(\mathbf{H}) = \mathcal{E}_U(\mathbf{H}) \frown \mathbf{H}_S$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        self.encode_unsigned(out);
        out.extend_from_slice(&self.seal_sig);
    }
}

/// A validator key $k \in \mathbb{K} = \mathbb{B}_{336}$ (GP §6.3).
pub type ValidatorKey = [u8; 336];

/// One entry of the recent blocks $\beta_H$ (GP v0.8.1 eq. `recenthistoryspec`): header hash $h$,
/// state root $s$, accumulation-output super-peak $b$, timeslot $t$, and the reported packages
/// $\mathbf{p}$ (work-package hash to segment root). Shared by the history transition (which builds it)
/// and guarantee checking (which reads it).
///
/// The reported packages are a `jam_collections::SortedMap`, kept in strictly ascending key order by
/// its API; it is read as jam-lean's `OctetDict` through `Bridge.JamCollections.sortedMap`.
pub struct RecentBlock {
    pub header_hash: Hash,
    pub state_root: Hash,
    pub acc_root: Hash,
    pub slot: u32,
    pub reported: jam_collections::SortedMap<Hash, Hash>,
}

/// A pair $(s, \mathbf{d})$ of the preimages extrinsic $\mathbf{E}_P$ (GP eq. `xtpreimages`): the requesting
/// service and the data.
pub struct Preimage {
    /// $s$, the service.
    pub requester: u32,
    /// $\mathbf{d}$, the data.
    pub blob: Vec<u8>,
}

/// $\mathcal{E}$ of a boolean: $\mathcal{E}(0)$ or $\mathcal{E}(1)$ (GP Appendix C).
///
/// Refines `JAM.Codec.bool b`.
pub fn encode_bool(b: bool, out: &mut Vec<u8>) {
    encode_nat(if b { 1 } else { 0 }, out);
}

impl Encode for Judgment {
    /// $\mathcal{E}(v) \frown \mathcal{E}_2(i) \frown s$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_bool(self.valid, out);
        encode_fixed(2, self.index as u64, out);
        encode_signature(&self.signature, out);
    }
}

impl Encode for Verdict {
    /// $r \frown \mathcal{E}_4(a) \frown \mathcal{E}(\updownarrow\mathbf{j})$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.target, out);
        encode_fixed(4, self.age as u64, out);
        encode_var_seq(&self.votes, out);
    }
}

impl Encode for Culprit {
    /// $r \frown f \frown s$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.target, out);
        encode_hash(&self.key, out);
        encode_signature(&self.signature, out);
    }
}

impl Encode for Fault {
    /// $r \frown \mathcal{E}(v) \frown f \frown s$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_hash(&self.target, out);
        encode_bool(self.valid, out);
        encode_hash(&self.key, out);
        encode_signature(&self.signature, out);
    }
}

impl Encode for Disputes {
    /// $\mathcal{E}_D$: $\mathcal{E}(\updownarrow\mathbf{v}, \updownarrow\mathbf{c}, \updownarrow\mathbf{f})$ (GP
    /// Appendix C; jam-lean `Disputes.encode`).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_var_seq(&self.verdicts, out);
        encode_var_seq(&self.culprits, out);
        encode_var_seq(&self.faults, out);
    }
}

impl Encode for TicketProof {
    /// $\mathcal{E}_1(e) \frown p$, an element of $\mathcal{E}_T$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(1, self.attempt as u64, out);
        out.extend_from_slice(&self.proof);
    }
}

impl Encode for Preimage {
    /// $\mathcal{E}_4(s) \frown \mathcal{E}(\updownarrow\mathbf{d})$, an element of $\mathcal{E}_P$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_fixed(4, self.requester as u64, out);
        encode_var(&self.blob, out);
    }
}

/// The extrinsic $\mathbf{E} = (\mathbf{E}_T, \mathbf{E}_P, \mathbf{E}_G, \mathbf{E}_A, \mathbf{E}_D)$ (GP v0.8.1
/// eq. `extrinsic`; jam-lean `Extrinsic`).
pub struct Extrinsic {
    /// $\mathbf{E}_T$, the tickets.
    pub tickets: Vec<TicketProof>,
    /// $\mathbf{E}_P$, the preimages.
    pub preimages: Vec<Preimage>,
    /// $\mathbf{E}_G$, the guarantees.
    pub guarantees: Vec<Guarantee>,
    /// $\mathbf{E}_A$, the assurances.
    pub assurances: Vec<Assurance>,
    /// $\mathbf{E}_D$, the disputes.
    pub disputes: Disputes,
}

impl Encode for Extrinsic {
    /// $\mathcal{E}_T \frown \mathcal{E}_P \frown \mathcal{E}_G \frown \mathcal{E}_A \frown \mathcal{E}_D$, in the
    /// order $\mathcal{E}(\mathbf{B})$ uses (GP Appendix C; jam-lean `Extrinsic.encode`).
    fn encode(&self, out: &mut Vec<u8>) {
        encode_var_seq(&self.tickets, out);
        encode_var_seq(&self.preimages, out);
        encode_var_seq(&self.guarantees, out);
        encode_var_seq(&self.assurances, out);
        self.disputes.encode(out);
    }
}

/// A block $\mathbf{B} = (\mathbf{H}, \mathbf{E})$ (GP eq. `block`).
pub struct Block {
    /// $\mathbf{H}$, the header.
    pub header: Header,
    /// $\mathbf{E}$, the extrinsic.
    pub extrinsic: Extrinsic,
}

impl Encode for Block {
    /// $\mathcal{E}(\mathbf{B}) = \mathcal{E}(\mathbf{H}) \frown \mathcal{E}(\mathbf{E})$ (GP Appendix C).
    fn encode(&self, out: &mut Vec<u8>) {
        self.header.encode(out);
        self.extrinsic.encode(out);
    }
}

/*
 * Decoders: $\mathcal{E}^{-1}$ (GP Appendix C).
 *
 * Each `*_at(bs, pos, ..)` reads one term starting at `bs[pos]` and returns it with the offset just
 * after it, or `None`. It refines the jam-lean decoder of the same term (`JAM.Decoder`, JAM/Decode.lean
 * and JAM/Block.lean) run at offset `pos`: it accepts exactly when jam-lean's does, with the same value
 * and offset. The `decode_*` functions run a decoder on a whole input and require every octet to be
 * read (`JAM.Decoder.run`).
 */

/// `N` octets at `pos`, as they are (the identity encoding of a fixed-length octet sequence).
///
/// Refines `JAM.Decoder.bytes N`.
pub fn bytes_at<const N: usize>(bs: &[u8], pos: usize) -> Option<([u8; N], usize)> {
    if pos > bs.len() || bs.len() - pos < N {
        return None;
    }
    let mut a = [0u8; N];
    let mut i = 0;
    while i < N {
        a[i] = bs[pos + i];
        i += 1;
    }
    Some((a, pos + N))
}

/// One octet at `pos`.
///
/// Refines `JAM.Decoder.byte`.
pub fn byte_at(bs: &[u8], pos: usize) -> Option<(u8, usize)> {
    if pos >= bs.len() {
        return None;
    }
    Some((bs[pos], pos + 1))
}

/// $\mathcal{E}_n^{-1}$: an `n`-octet little-endian natural at `pos`, for `n <= 8`.
///
/// Refines `JAM.Decoder.fixed n`.
pub fn fixed_at(bs: &[u8], pos: usize, n: usize) -> Option<(u64, usize)> {
    if pos > bs.len() || bs.len() - pos < n {
        return None;
    }
    Some((decode_le(bs, pos, n), pos + n))
}

/// The length prefix of $\updownarrow \mathbf{x}$ for a sequence whose terms take at least one octet
/// each: $\mathcal{E}^{-1}$ of the length, rejected if it exceeds the octets left.
///
/// Refines the prefix of `JAM.Decoder.varSeq`.
pub fn seq_len_at(bs: &[u8], pos: usize) -> Option<(usize, usize)> {
    match decode_nat(bs, pos) {
        None => None,
        Some((n, p)) => {
            if n > (bs.len() - p) as u64 {
                None
            } else {
                Some((n as usize, p))
            }
        }
    }
}

/// A ticket $\mathbb{T}$: $y$ then $\mathcal{E}_1(e)$.
///
/// Refines `JAM.Ticket.decode`.
pub fn ticket_at(bs: &[u8], pos: usize) -> Option<(Ticket, usize)> {
    match bytes_at::<32>(bs, pos) {
        None => None,
        Some((id, p)) => match fixed_at(bs, p, 1) {
            None => None,
            Some((e, q)) => Some((Ticket { id, attempt: e as u8 }, q)),
        },
    }
}

/// A validator's keys in the epoch marker: two 32-octet keys.
pub fn validator_keys_at(bs: &[u8], pos: usize) -> Option<(ValidatorKeys, usize)> {
    match bytes_at::<32>(bs, pos) {
        None => None,
        Some((b, p)) => match bytes_at::<32>(bs, p) {
            None => None,
            Some((e, q)) => Some((ValidatorKeys { bandersnatch: b, ed25519: e }, q)),
        },
    }
}

/// `n` validator key pairs in sequence, appended to `acc`.
fn validators_at(bs: &[u8], pos: usize, n: usize, mut acc: Vec<ValidatorKeys>)
    -> Option<(Vec<ValidatorKeys>, usize)> {
    let mut p = pos;
    let mut i = 0;
    while i < n {
        match validator_keys_at(bs, p) {
            None => return None,
            Some((k, q)) => {
                acc.push(k);
                p = q;
            }
        }
        i += 1;
    }
    Some((acc, p))
}

/// $\mathcal{E}_E^{-1}$: 0 for no epoch marker; 1, $\eta_0$, $\eta_1$ and $\updownarrow \mathbf{k}$ otherwise;
/// any other discriminator is rejected.
///
/// Refines `JAM.decodeEpochMark`.
pub fn epoch_mark_at(bs: &[u8], pos: usize) -> Option<(Option<EpochMark>, usize)> {
    match decode_nat(bs, pos) {
        None => None,
        Some((d, p)) => {
            if d == 0 {
                Some((None, p))
            } else if d == 1 {
                match bytes_at::<32>(bs, p) {
                    None => None,
                    Some((entropy, p1)) => match bytes_at::<32>(bs, p1) {
                        None => None,
                        Some((tickets_entropy, p2)) => match seq_len_at(bs, p2) {
                            None => None,
                            Some((n, p3)) => match validators_at(bs, p3, n, Vec::new()) {
                                None => None,
                                Some((validators, p4)) => Some((
                                    Some(EpochMark { entropy, tickets_entropy, validators }),
                                    p4,
                                )),
                            },
                        },
                    },
                }
            } else {
                None
            }
        }
    }
}

/// `n` tickets in sequence, appended to `acc`.
fn tickets_at(bs: &[u8], pos: usize, n: usize, mut acc: Vec<Ticket>) -> Option<(Vec<Ticket>, usize)> {
    let mut p = pos;
    let mut i = 0;
    while i < n {
        match ticket_at(bs, p) {
            None => return None,
            Some((t, q)) => {
                acc.push(t);
                p = q;
            }
        }
        i += 1;
    }
    Some((acc, p))
}

/// $\mathcal{E}^{-1}(¿\mathbf{H}_W)$: 0 for no marker; 1 then `epoch_len` tickets; any other octet is
/// rejected.
///
/// Refines `JAM.Decoder.opt (JAM.Decoder.seqN epoch_len JAM.Ticket.decode)`.
pub fn winners_mark_at(bs: &[u8], pos: usize, epoch_len: usize) -> Option<(Option<Vec<Ticket>>, usize)> {
    match byte_at(bs, pos) {
        None => None,
        Some((d, p)) => {
            if d == 0 {
                Some((None, p))
            } else if d == 1 {
                match tickets_at(bs, p, epoch_len, Vec::new()) {
                    None => None,
                    Some((ts, q)) => Some((Some(ts), q)),
                }
            } else {
                None
            }
        }
    }
}

/// `n` 32-octet keys in sequence, appended to `acc`.
fn hashes_at(bs: &[u8], pos: usize, n: usize, mut acc: Vec<Hash>) -> Option<(Vec<Hash>, usize)> {
    let mut p = pos;
    let mut i = 0;
    while i < n {
        match bytes_at::<32>(bs, p) {
            None => return None,
            Some((h, q)) => {
                acc.push(h);
                p = q;
            }
        }
        i += 1;
    }
    Some((acc, p))
}

/// $\mathcal{E}^{-1}(\updownarrow \mathbf{x})$ for a sequence of 32-octet keys.
///
/// Refines `JAM.Decoder.varSeq (JAM.Decoder.bytes 32)`.
pub fn var_hashes_at(bs: &[u8], pos: usize) -> Option<(Vec<Hash>, usize)> {
    match seq_len_at(bs, pos) {
        None => None,
        Some((n, p)) => hashes_at(bs, p, n, Vec::new()),
    }
}

/// $\mathcal{E}^{-1}$ for the header $\mathbf{H}$, whose winning-tickets marker holds `epoch_len`
/// tickets: the fields in the order of $\mathcal{E}(\mathbf{H})$.
///
/// Refines `JAM.Header.decode p` for `p.epochLen = epoch_len`.
pub fn header_at(bs: &[u8], pos: usize, epoch_len: usize) -> Option<(Header, usize)> {
    let (parent, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
    let (prior_state_root, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (extrinsic_hash, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (slot, p) = match fixed_at(bs, p, 4) { None => return None, Some(r) => r };
    let (epoch_mark, p) = match epoch_mark_at(bs, p) { None => return None, Some(r) => r };
    let (winners_mark, p) = match winners_mark_at(bs, p, epoch_len) { None => return None, Some(r) => r };
    let (author_index, p) = match fixed_at(bs, p, 2) { None => return None, Some(r) => r };
    let (vrf_sig, p) = match bytes_at::<96>(bs, p) { None => return None, Some(r) => r };
    let (offenders_mark, p) = match var_hashes_at(bs, p) { None => return None, Some(r) => r };
    let (seal_sig, p) = match bytes_at::<96>(bs, p) { None => return None, Some(r) => r };
    Some((
        Header {
            parent,
            prior_state_root,
            extrinsic_hash,
            slot: slot as u32,
            epoch_mark,
            winners_mark,
            offenders_mark,
            author_index: author_index as u16,
            vrf_sig,
            seal_sig,
        },
        p,
    ))
}

/// $\mathcal{E}^{-1}$ for a whole encoded header: the header, if `bs` is exactly one encoded header
/// (every octet read).
///
/// Refines `JAM.Decoder.run (JAM.Header.decode p) bs` for `p.epochLen = epoch_len`.
pub fn decode_header(bs: &[u8], epoch_len: usize) -> Option<Header> {
    match header_at(bs, 0, epoch_len) {
        None => None,
        Some((h, p)) => {
            if p == bs.len() {
                Some(h)
            } else {
                None
            }
        }
    }
}

/*
 * Decoders of the extrinsic and the block (GP Appendix C; jam-lean JAM/Decode.lean and JAM/Block.lean).
 */

/// A term with a decoder at an offset: the element type `T` of a decoded sequence.
pub trait DecodeAt: Sized {
    /// Reads one term at `bs[pos]`: the term and the offset just after it, or `None`.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Self, usize)>;
}

/// `n` terms in sequence, appended to `acc`.
///
/// Refines `JAM.Decoder.seqN n d` when `T::decode_at` refines `d`.
pub fn seq_at<T: DecodeAt>(bs: &[u8], pos: usize, n: usize, mut acc: Vec<T>) -> Option<(Vec<T>, usize)> {
    let mut p = pos;
    let mut i = 0;
    while i < n {
        match T::decode_at(bs, p) {
            None => return None,
            Some((x, q)) => {
                acc.push(x);
                p = q;
            }
        }
        i += 1;
    }
    Some((acc, p))
}

/// $\mathcal{E}^{-1}(\updownarrow \mathbf{x})$: the length, then that many terms.
///
/// Refines `JAM.Decoder.varSeq d` when `T::decode_at` refines `d`.
pub fn var_seq_at<T: DecodeAt>(bs: &[u8], pos: usize) -> Option<(Vec<T>, usize)> {
    match seq_len_at(bs, pos) {
        None => None,
        Some((n, p)) => seq_at(bs, p, n, Vec::new()),
    }
}

/// $\mathcal{E}^{-1}(\updownarrow x)$ for an octet sequence: $\mathcal{E}^{-1}$ of the length, then that many octets.
///
/// Refines `JAM.Decoder.var`.
pub fn var_at(bs: &[u8], pos: usize) -> Option<(Vec<u8>, usize)> {
    match decode_nat(bs, pos) {
        None => None,
        Some((n, p)) => {
            if n > (bs.len() - p) as u64 {
                return None;
            }
            let n = n as usize;
            let mut v = Vec::new();
            let mut i = 0;
            while i < n {
                v.push(bs[p + i]);
                i += 1;
            }
            Some((v, p + n))
        }
    }
}

/// A Boolean: the octet 0 or 1; any other octet is rejected.
///
/// Refines `JAM.Decoder.bool`.
pub fn bool_at(bs: &[u8], pos: usize) -> Option<(bool, usize)> {
    match byte_at(bs, pos) {
        None => None,
        Some((b, p)) => {
            if b == 0 {
                Some((false, p))
            } else if b == 1 {
                Some((true, p))
            } else {
                None
            }
        }
    }
}

/// Bit `i` (least significant first) of the octets at `bs[pos..]`. Requires `pos + i / 8 < bs.len()`.
fn bit_at(bs: &[u8], pos: usize, i: usize) -> bool {
    (bs[pos + i / 8] >> (i % 8)) & 1 == 1
}

/// $\mathcal{E}^{-1}$ of a bit sequence of length `n`: $\lceil n / 8 \rceil$ octets, least significant bit first;
/// rejected if a padding bit (a bit of the last octet past bit `n`) is set.
///
/// Refines `JAM.Decoder.bits n`.
pub fn bits_at(bs: &[u8], pos: usize, n: usize) -> Option<(Vec<bool>, usize)> {
    let len = n / 8 + if n % 8 == 0 { 0 } else { 1 };
    if pos > bs.len() || bs.len() - pos < len {
        return None;
    }
    let mut v = Vec::new();
    let mut i = 0;
    while i < n {
        v.push(bit_at(bs, pos, i));
        i += 1;
    }
    if n % 8 != 0 && bs[pos + n / 8] >> (n % 8) != 0 {
        return None;
    }
    Some((v, pos + len))
}

/// $\mathcal{E}^{-1}$ of a set of hashes: $\updownarrow$ keys, rejected unless strictly ascending.
///
/// Refines `JAM.Decoder.varHashSet`.
pub fn hash_set_at(bs: &[u8], pos: usize) -> Option<(HashSet, usize)> {
    match var_hashes_at(bs, pos) {
        None => None,
        Some((v, p)) => match HashSet::from_sorted(v) {
            None => None,
            Some(s) => Some((s, p)),
        },
    }
}

impl DecodeAt for HashPair {
    /// $k$ then $v$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(HashPair, usize)> {
        let (key, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
        let (value, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
        Some((HashPair { key, value }, p))
    }
}

/// $\mathcal{E}^{-1}$ of a dictionary of hashes: $\updownarrow$ pairs, rejected unless the keys are strictly
/// ascending.
///
/// Refines `JAM.Decoder.varHashDict`.
pub fn hash_dict_at(bs: &[u8], pos: usize) -> Option<(HashDict, usize)> {
    match var_seq_at::<HashPair>(bs, pos) {
        None => None,
        Some((v, p)) => match HashDict::from_sorted(v) {
            None => None,
            Some(d) => Some((d, p)),
        },
    }
}

/// The refinement context, in the order of its encoding.
///
/// Refines `JAM.RefineContext.decode`.
pub fn refine_context_at(bs: &[u8], pos: usize) -> Option<(RefineContext, usize)> {
    let (anchor_hash, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
    let (anchor_slot, p) = match fixed_at(bs, p, 4) { None => return None, Some(r) => r };
    let (anchor_state_root, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (anchor_acc_out_log, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (lookup_anchor_hash, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (lookup_anchor_slot, p) = match fixed_at(bs, p, 4) { None => return None, Some(r) => r };
    let (lookup_anchor_state_root, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (prerequisites, p) = match hash_set_at(bs, p) { None => return None, Some(r) => r };
    Some((
        RefineContext {
            anchor_hash,
            anchor_slot: anchor_slot as u32,
            anchor_state_root,
            anchor_acc_out_log,
            lookup_anchor_hash,
            lookup_anchor_slot: lookup_anchor_slot as u32,
            lookup_anchor_state_root,
            prerequisites,
        },
        p,
    ))
}

/// $O^{-1}$: discriminator 0 then $\updownarrow o$, or an error discriminator 1 to 6; anything else is rejected.
///
/// Refines `JAM.WorkResult.decode`.
pub fn work_result_at(bs: &[u8], pos: usize) -> Option<(WorkResult, usize)> {
    match decode_nat(bs, pos) {
        None => None,
        Some((d, p)) => {
            if d == 0 {
                match var_at(bs, p) {
                    None => None,
                    Some((o, q)) => Some((WorkResult::Ok(o), q)),
                }
            } else if d == 1 {
                Some((WorkResult::Err(WorkError::OutOfGas), p))
            } else if d == 2 {
                Some((WorkResult::Err(WorkError::Panic), p))
            } else if d == 3 {
                Some((WorkResult::Err(WorkError::BadExports), p))
            } else if d == 4 {
                Some((WorkResult::Err(WorkError::Oversize), p))
            } else if d == 5 {
                Some((WorkResult::Err(WorkError::Bad), p))
            } else if d == 6 {
                Some((WorkResult::Err(WorkError::Big), p))
            } else {
                None
            }
        }
    }
}

impl DecodeAt for WorkDigest {
    /// The fields in the order of $\mathcal{E}$ of a work digest.
    ///
    /// Refines `JAM.WorkDigest.decode`.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(WorkDigest, usize)> {
        let (service, p) = match fixed_at(bs, pos, 4) { None => return None, Some(r) => r };
        let (code_hash, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
        let (payload_hash, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
        let (gas_limit, p) = match fixed_at(bs, p, 8) { None => return None, Some(r) => r };
        let (result, p) = match work_result_at(bs, p) { None => return None, Some(r) => r };
        let (gas_used, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
        let (import_count, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
        let (extrinsic_count, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
        let (extrinsic_size, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
        let (export_count, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
        Some((
            WorkDigest {
                service: service as u32,
                code_hash,
                payload_hash,
                gas_limit,
                result,
                gas_used,
                import_count,
                extrinsic_count,
                extrinsic_size,
                export_count,
            },
            p,
        ))
    }
}

/// The availability specification, in the order of its encoding.
///
/// Refines `JAM.AvailabilitySpec.decode`.
pub fn availability_spec_at(bs: &[u8], pos: usize) -> Option<(AvailabilitySpec, usize)> {
    let (package_hash, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
    let (bundle_length, p) = match fixed_at(bs, p, 4) { None => return None, Some(r) => r };
    let (erasure_root, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (erasure_shards, p) = match fixed_at(bs, p, 2) { None => return None, Some(r) => r };
    let (segment_root, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (segment_count, p) = match fixed_at(bs, p, 2) { None => return None, Some(r) => r };
    Some((
        AvailabilitySpec {
            package_hash,
            bundle_length: bundle_length as u32,
            erasure_root,
            erasure_shards: erasure_shards as u16,
            segment_root,
            segment_count: segment_count as u16,
        },
        p,
    ))
}

/// The work report, in the order of its encoding. The core index $c$ is read as $\mathcal{E}^{-1}$ of a natural;
/// a core index of $2^{16}$ or more is rejected, as the field is a `u16`. jam-lean's decoder accepts any
/// natural there; the refinement theorem states the difference.
///
/// Refines `JAM.WorkReport.decode` on reports whose core index is below $2^{16}$.
pub fn work_report_at(bs: &[u8], pos: usize) -> Option<(WorkReport, usize)> {
    let (spec, p) = match availability_spec_at(bs, pos) { None => return None, Some(r) => r };
    let (context, p) = match refine_context_at(bs, p) { None => return None, Some(r) => r };
    let (core, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
    if core >= 65536 {
        return None;
    }
    let (authorizer_hash, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
    let (auth_gas_used, p) = match decode_nat(bs, p) { None => return None, Some(r) => r };
    let (auth_trace, p) = match var_at(bs, p) { None => return None, Some(r) => r };
    let (segment_root_lookup, p) = match hash_dict_at(bs, p) { None => return None, Some(r) => r };
    let (digests, p) = match var_seq_at::<WorkDigest>(bs, p) { None => return None, Some(r) => r };
    Some((
        WorkReport {
            spec,
            context,
            core: core as u16,
            authorizer_hash,
            auth_gas_used,
            auth_trace,
            segment_root_lookup,
            digests,
        },
        p,
    ))
}

impl DecodeAt for Credential {
    /// $\mathcal{E}_2(v)$ then $s$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Credential, usize)> {
        let (validator, p) = match fixed_at(bs, pos, 2) { None => return None, Some(r) => r };
        let (signature, p) = match bytes_at::<64>(bs, p) { None => return None, Some(r) => r };
        Some((Credential { validator: validator as u16, signature }, p))
    }
}

impl DecodeAt for Guarantee {
    /// The report, $\mathcal{E}_4(t)$, then $\updownarrow$ the credential.
    ///
    /// Refines `JAM.Guarantee.decode` on reports whose core index is below $2^{16}$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Guarantee, usize)> {
        let (report, p) = match work_report_at(bs, pos) { None => return None, Some(r) => r };
        let (slot, p) = match fixed_at(bs, p, 4) { None => return None, Some(r) => r };
        let (credential, p) = match var_seq_at::<Credential>(bs, p) { None => return None, Some(r) => r };
        Some((Guarantee { report, slot: slot as u32, credential }, p))
    }
}

/// An assurance whose bit field has `core_count` bits: $f$, $\mathcal{E}_2(v)$, then $s$.
pub fn assurance_at(bs: &[u8], pos: usize, core_count: usize) -> Option<(Assurance, usize)> {
    let (bitfield, p) = match bits_at(bs, pos, core_count) { None => return None, Some(r) => r };
    let (assurer, p) = match fixed_at(bs, p, 2) { None => return None, Some(r) => r };
    let (signature, p) = match bytes_at::<64>(bs, p) { None => return None, Some(r) => r };
    Some((Assurance { bitfield, assurer: assurer as u16, signature }, p))
}

/// `n` assurances in sequence, appended to `acc`.
fn assurances_seq_at(bs: &[u8], pos: usize, core_count: usize, n: usize, mut acc: Vec<Assurance>)
    -> Option<(Vec<Assurance>, usize)> {
    let mut p = pos;
    let mut i = 0;
    while i < n {
        match assurance_at(bs, p, core_count) {
            None => return None,
            Some((a, q)) => {
                acc.push(a);
                p = q;
            }
        }
        i += 1;
    }
    Some((acc, p))
}

/// $\mathcal{E}_A^{-1}$, each bit field with `core_count` bits.
///
/// Refines `JAM.decodeAssurances p` for `p.coreCount = core_count`.
pub fn assurances_at(bs: &[u8], pos: usize, core_count: usize) -> Option<(Vec<Assurance>, usize)> {
    match seq_len_at(bs, pos) {
        None => None,
        Some((n, p)) => assurances_seq_at(bs, p, core_count, n, Vec::new()),
    }
}

impl DecodeAt for TicketProof {
    /// $\mathcal{E}_1(e)$ then the 784-octet proof.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(TicketProof, usize)> {
        let (attempt, p) = match fixed_at(bs, pos, 1) { None => return None, Some(r) => r };
        let (proof, p) = match bytes_at::<784>(bs, p) { None => return None, Some(r) => r };
        Some((TicketProof { attempt: attempt as u8, proof }, p))
    }
}

impl DecodeAt for Preimage {
    /// $\mathcal{E}_4(s)$ then $\updownarrow \mathbf{d}$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Preimage, usize)> {
        let (requester, p) = match fixed_at(bs, pos, 4) { None => return None, Some(r) => r };
        let (blob, p) = match var_at(bs, p) { None => return None, Some(r) => r };
        Some((Preimage { requester: requester as u32, blob }, p))
    }
}

impl DecodeAt for Judgment {
    /// A Boolean, $\mathcal{E}_2(i)$, then $s$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Judgment, usize)> {
        let (valid, p) = match bool_at(bs, pos) { None => return None, Some(r) => r };
        let (index, p) = match fixed_at(bs, p, 2) { None => return None, Some(r) => r };
        let (signature, p) = match bytes_at::<64>(bs, p) { None => return None, Some(r) => r };
        Some((Judgment { valid, index: index as u16, signature }, p))
    }
}

impl DecodeAt for Verdict {
    /// $r$, $\mathcal{E}_4(a)$, then $\updownarrow \mathbf{j}$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Verdict, usize)> {
        let (target, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
        let (age, p) = match fixed_at(bs, p, 4) { None => return None, Some(r) => r };
        let (votes, p) = match var_seq_at::<Judgment>(bs, p) { None => return None, Some(r) => r };
        Some((Verdict { target, age: age as u32, votes }, p))
    }
}

impl DecodeAt for Culprit {
    /// $r$, $f$, then $s$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Culprit, usize)> {
        let (target, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
        let (key, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
        let (signature, p) = match bytes_at::<64>(bs, p) { None => return None, Some(r) => r };
        Some((Culprit { target, key, signature }, p))
    }
}

impl DecodeAt for Fault {
    /// $r$, a Boolean, $f$, then $s$.
    fn decode_at(bs: &[u8], pos: usize) -> Option<(Fault, usize)> {
        let (target, p) = match bytes_at::<32>(bs, pos) { None => return None, Some(r) => r };
        let (valid, p) = match bool_at(bs, p) { None => return None, Some(r) => r };
        let (key, p) = match bytes_at::<32>(bs, p) { None => return None, Some(r) => r };
        let (signature, p) = match bytes_at::<64>(bs, p) { None => return None, Some(r) => r };
        Some((Fault { target, valid, key, signature }, p))
    }
}

/// $\mathcal{E}_D^{-1}$: $\updownarrow$ verdicts, culprits, then faults.
///
/// Refines `JAM.Disputes.decode`.
pub fn disputes_at(bs: &[u8], pos: usize) -> Option<(Disputes, usize)> {
    let (verdicts, p) = match var_seq_at::<Verdict>(bs, pos) { None => return None, Some(r) => r };
    let (culprits, p) = match var_seq_at::<Culprit>(bs, p) { None => return None, Some(r) => r };
    let (faults, p) = match var_seq_at::<Fault>(bs, p) { None => return None, Some(r) => r };
    Some((Disputes { verdicts, culprits, faults }, p))
}

/// $\mathcal{E}^{-1}$ for the extrinsic $\mathbf{E}$, each assurance bit field with `core_count` bits: tickets,
/// preimages, guarantees, assurances, then disputes.
///
/// Refines `JAM.Extrinsic.decode p` for `p.coreCount = core_count`, on extrinsics whose guarantees'
/// core indices are below $2^{16}$.
pub fn extrinsic_at(bs: &[u8], pos: usize, core_count: usize) -> Option<(Extrinsic, usize)> {
    let (tickets, p) = match var_seq_at::<TicketProof>(bs, pos) { None => return None, Some(r) => r };
    let (preimages, p) = match var_seq_at::<Preimage>(bs, p) { None => return None, Some(r) => r };
    let (guarantees, p) = match var_seq_at::<Guarantee>(bs, p) { None => return None, Some(r) => r };
    let (assurances, p) = match assurances_at(bs, p, core_count) { None => return None, Some(r) => r };
    let (disputes, p) = match disputes_at(bs, p) { None => return None, Some(r) => r };
    Some((Extrinsic { tickets, preimages, guarantees, assurances, disputes }, p))
}

/// $\mathcal{E}^{-1}$ for a whole encoded extrinsic: the extrinsic, if `bs` is exactly one (every octet read).
///
/// Refines `JAM.Decoder.run (JAM.Extrinsic.decode p) bs` for `p.coreCount = core_count`, on extrinsics
/// whose guarantees' core indices are below $2^{16}$.
pub fn decode_extrinsic(bs: &[u8], core_count: usize) -> Option<Extrinsic> {
    match extrinsic_at(bs, 0, core_count) {
        None => None,
        Some((x, p)) => {
            if p == bs.len() {
                Some(x)
            } else {
                None
            }
        }
    }
}

/// $\mathcal{E}^{-1}$ for the block $\mathbf{B}$: the header, then the extrinsic.
///
/// Refines `JAM.Block.decode p` for `p.epochLen = epoch_len` and `p.coreCount = core_count`, on blocks whose
/// guarantees' core indices are below $2^{16}$.
pub fn block_at(bs: &[u8], pos: usize, epoch_len: usize, core_count: usize) -> Option<(Block, usize)> {
    let (header, p) = match header_at(bs, pos, epoch_len) { None => return None, Some(r) => r };
    let (extrinsic, p) = match extrinsic_at(bs, p, core_count) { None => return None, Some(r) => r };
    Some((Block { header, extrinsic }, p))
}

/// $\mathcal{E}^{-1}$ for a whole encoded block: the block, if `bs` is exactly one (every octet read).
///
/// Refines `JAM.Decoder.run (JAM.Block.decode p) bs` for `p.epochLen = epoch_len` and
/// `p.coreCount = core_count`, on blocks whose guarantees' core indices are below $2^{16}$.
pub fn decode_block(bs: &[u8], epoch_len: usize, core_count: usize) -> Option<Block> {
    match block_at(bs, 0, epoch_len, core_count) {
        None => None,
        Some((b, p)) => {
            if p == bs.len() {
                Some(b)
            } else {
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixed(l: usize, x: u64) -> Vec<u8> {
        let mut v = Vec::new();
        encode_fixed(l, x, &mut v);
        v
    }

    fn nat(x: u64) -> Vec<u8> {
        let mut v = Vec::new();
        encode_nat(x, &mut v);
        v
    }

    /// Independent reference straight from the paper's definition, in u128 to avoid overflow.
    fn nat_ref(x: u64) -> Vec<u8> {
        let x = x as u128;
        if x == 0 {
            return vec![0];
        }
        for l in 0..8u32 {
            if (1u128 << (7 * l)) <= x && x < (1u128 << (7 * (l + 1))) {
                let mut v = vec![(256 - (1u128 << (8 - l)) + (x >> (8 * l))) as u8];
                for k in 0..l {
                    v.push(((x >> (8 * k)) & 0xff) as u8);
                }
                return v;
            }
        }
        let mut v = vec![255];
        for k in 0..8 {
            v.push(((x >> (8 * k)) & 0xff) as u8);
        }
        v
    }

    #[test]
    fn nat_examples() {
        assert_eq!(nat(0), vec![0]);
        assert_eq!(nat(127), vec![127]);
        assert_eq!(nat(128), vec![0x80, 0x80]);
        assert_eq!(nat(0x3fff), vec![0xbf, 0xff]);
        assert_eq!(nat(0x4000), vec![0xc0, 0x00, 0x40]);
        assert_eq!(nat(u64::MAX), vec![0xff; 9]);
    }

    #[test]
    fn nat_matches_reference() {
        for k in 0..64 {
            for d in [0u64, 1, 2] {
                let a = (1u64 << k).wrapping_sub(d);
                let b = (1u64 << k).wrapping_add(d);
                assert_eq!(nat(a), nat_ref(a));
                assert_eq!(nat(b), nat_ref(b));
            }
        }
        let mut x: u64 = 0;
        for _ in 0..100_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x >> 58); // shift from the high bits: the low 6 bits cycle with period 64
            assert_eq!(nat(y), nat_ref(y));
        }
    }

    #[test]
    fn var_and_seq() {
        let mut v = Vec::new();
        encode_var(&[9; 200], &mut v);
        assert_eq!(&v[..2], &[0x80, 200]);
        assert_eq!(v.len(), 202);
        let mut v = Vec::new();
        encode_seq(&[1u32, 0x01020304], &mut v);
        assert_eq!(v, vec![1, 0, 0, 0, 4, 3, 2, 1]);
        let mut v = Vec::new();
        encode_var_seq(&[1u32, 0x01020304], &mut v);
        assert_eq!(v, vec![2, 1, 0, 0, 0, 4, 3, 2, 1]);
        let mut v = vec![7];
        encode_var_seq::<u32>(&[], &mut v);
        assert_eq!(v, vec![7, 0]);
    }

    #[test]
    fn decode_round_trip() {
        let mut x: u64 = 0;
        for k in 0..64 {
            for v in [(1u64 << k).wrapping_sub(1), 1u64 << k, (1u64 << k) + 1] {
                let mut bs = vec![0xaa];
                encode_nat(v, &mut bs);
                bs.push(0x55);
                assert_eq!(decode_nat(&bs, 1), Some((v, bs.len() - 1)));
            }
        }
        for _ in 0..100_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x >> 58); // shift from the high bits: the low 6 bits cycle with period 64
            let bs = nat(y);
            assert_eq!(decode_nat(&bs, 0), Some((y, bs.len())));
        }
    }

    #[test]
    fn decode_rejects() {
        assert_eq!(decode_nat(&[], 0), None);
        assert_eq!(decode_nat(&[0x80], 0), None); // truncated
        assert_eq!(decode_nat(&[0x80, 0x05], 0), None); // non-canonical: 5 encodes as [5]
        assert_eq!(decode_nat(&[0xff, 1, 0, 0, 0, 0, 0, 0, 0], 0), None); // non-canonical: 1 encodes as [1]
        assert_eq!(decode_nat(&[0xff, 0, 0, 0, 0, 0, 0, 0, 1], 0), Some((1 << 56, 9)));
        assert_eq!(decode_nat(&[0xff; 8], 0), None); // truncated
        assert_eq!(decode_nat(&[7], 1), None);
        assert_eq!(decode_nat(&[7], 0), Some((7, 1)));
    }

    #[test]
    fn hash_set_checks_order() {
        let a = [0u8; 32];
        let mut b = [0u8; 32];
        b[31] = 1;
        let mut c = [0u8; 32];
        c[0] = 1;
        assert!(HashSet::from_sorted(vec![a, b, c]).is_some());
        assert!(HashSet::from_sorted(vec![]).is_some());
        assert!(HashSet::from_sorted(vec![a, a]).is_none());
        assert!(HashSet::from_sorted(vec![c, b]).is_none());
    }

    #[test]
    fn fixed_examples() {
        assert_eq!(fixed(0, 0x1234), Vec::<u8>::new());
        assert_eq!(fixed(1, 0x1234), vec![0x34]);
        assert_eq!(fixed(2, 0x1234), vec![0x34, 0x12]);
        assert_eq!(fixed(4, 0x0102_0304), vec![4, 3, 2, 1]);
        assert_eq!(fixed(8, u64::MAX), vec![0xff; 8]);
        assert_eq!(fixed(10, 0x0102), vec![2, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn fixed_appends() {
        let mut v = vec![9, 9];
        encode_fixed(3, 0x0a0b0c, &mut v);
        assert_eq!(v, vec![9, 9, 0x0c, 0x0b, 0x0a]);
    }

    #[test]
    fn fixed_matches_reference() {
        // Independent reference from the paper: octet k is floor(x / 256^k) mod 256.
        let mut x: u64 = 1;
        for _ in 0..10_000 {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let y = x >> (x >> 58); // shift from the high bits: the low 6 bits cycle with period 64
            for l in 0..12usize {
                let r: Vec<u8> = (0..l)
                    .map(|k| ((y as u128 >> (8 * k as u32)) & 0xff) as u8)
                    .collect();
                assert_eq!(fixed(l, y), r);
            }
        }
    }

    // Tests added for surviving mutants (`cargo mutants`); each targets one check.

    /// Truncation at a nonzero offset: the bound is `bs.len() - pos - 1`, so `pos` must count.
    #[test]
    fn decode_rejects_truncated_at_offset() {
        assert_eq!(decode_nat(&[7, 0x80], 1), None); // one octet missing after pos 1
        assert_eq!(decode_nat(&[7, 7, 0xc1, 0], 2), None); // needs 2 more octets, has 1
        assert_eq!(decode_nat(&[7, 0x80, 0x80], 1), Some((0x80, 3))); // complete: accepted
    }

    fn h(last: u8, first: u8) -> Hash {
        let mut x = [0u8; 32];
        x[0] = first;
        x[31] = last;
        x
    }

    fn pair(k: Hash, v: Hash) -> HashPair {
        HashPair { key: k, value: v }
    }

    #[test]
    fn hash_dict_accepts_ascending_keys() {
        let (a, b, c) = (h(0, 0), h(1, 0), h(0, 1));
        assert!(HashDict::from_sorted(vec![]).is_some());
        assert!(HashDict::from_sorted(vec![pair(a, c)]).is_some());
        assert!(HashDict::from_sorted(vec![pair(a, c), pair(b, a)]).is_some());
        assert!(HashDict::from_sorted(vec![pair(a, c), pair(b, a), pair(c, b)]).is_some());
    }

    #[test]
    fn hash_dict_rejects_equal_keys() {
        let (a, b) = (h(0, 0), h(1, 0));
        assert!(HashDict::from_sorted(vec![pair(a, a), pair(a, b)]).is_none());
    }

    #[test]
    fn hash_dict_rejects_descending_keys() {
        let (a, b) = (h(0, 0), h(1, 0));
        assert!(HashDict::from_sorted(vec![pair(b, a), pair(a, a)]).is_none());
    }

    #[test]
    fn hash_dict_rejects_late_descent() {
        // Only the last adjacent pair is out of order: the loop must reach the end.
        let (a, b, c) = (h(0, 0), h(1, 0), h(0, 1));
        assert!(HashDict::from_sorted(vec![pair(a, a), pair(c, a), pair(b, a)]).is_none());
    }

    #[test]
    fn hash_dict_order_is_by_key_not_value() {
        let (a, b) = (h(0, 0), h(1, 0));
        assert!(HashDict::from_sorted(vec![pair(a, b), pair(b, a)]).is_some());
        assert!(HashDict::from_sorted(vec![pair(b, a), pair(a, b)]).is_none());
    }

    #[test]
    fn hash_encodes_as_itself() {
        let x = h(7, 9);
        let mut v = vec![1];
        x.encode(&mut v);
        let mut want = vec![1];
        want.extend_from_slice(&x);
        assert_eq!(v, want);
    }

    #[test]
    fn hash_pair_encodes_key_then_value() {
        let (k, x) = (h(1, 2), h(3, 4));
        let mut v = Vec::new();
        pair(k, x).encode(&mut v);
        let mut want = k.to_vec();
        want.extend_from_slice(&x);
        assert_eq!(v, want);
    }

    #[test]
    fn import_spec_package_sets_top_bit() {
        let r = h(5, 6);
        let mut v = Vec::new();
        ImportSpec { root: SegmentRoot::Package(r), index: 0x0102 }.encode(&mut v);
        let mut want = r.to_vec();
        want.extend_from_slice(&[0x02, 0x81]); // E_2(0x0102 + 2^15)
        assert_eq!(v, want);
        let mut w = Vec::new();
        ImportSpec { root: SegmentRoot::Root(r), index: 0x0102 }.encode(&mut w);
        assert_eq!(&w[32..], &[0x02, 0x01]);
    }

    #[test]
    fn as_slice_returns_the_elements() {
        let (a, b) = (h(0, 0), h(1, 0));
        let s = HashSet::from_sorted(vec![a, b]).unwrap();
        assert_eq!(s.as_slice(), &[a, b]);
        assert!(HashSet::empty().as_slice().is_empty());
        let d = HashDict::from_sorted(vec![pair(a, b), pair(b, a)]).unwrap();
        let got: Vec<(Hash, Hash)> = d.as_slice().iter().map(|p| (p.key, p.value)).collect();
        assert_eq!(got, vec![(a, b), (b, a)]);
        assert!(HashDict::empty().as_slice().is_empty());
    }
    /// Independent reference for E(bits) straight from the paper: bit i of octet k is bs[8k + i].
    fn bits_ref(bs: &[bool]) -> Vec<u8> {
        (0..(bs.len() + 7) / 8)
            .map(|k| (0..8).map(|i| if bs.get(8 * k + i) == Some(&true) { 1u8 << i } else { 0 }).sum())
            .collect()
    }

    #[test]
    fn bits_match_reference() {
        let mut seed: u32 = 1;
        for n in 0..70 {
            let mut bs = Vec::new();
            for _ in 0..n {
                seed = seed.wrapping_mul(1103515245).wrapping_add(12345);
                bs.push(seed >> 16 & 1 == 1);
            }
            let mut out = Vec::new();
            encode_bits(&bs, &mut out);
            assert_eq!(out, bits_ref(&bs), "n = {n}");
        }
        let mut out = Vec::new();
        encode_bits(&[true, false, false, false, false, false, false, false, false, true], &mut out);
        assert_eq!(out, vec![1, 2]);
    }

    #[test]
    fn credential_assurance_layout() {
        let mut out = Vec::new();
        Credential { validator: 0x0102, signature: [7; 64] }.encode(&mut out);
        assert_eq!(&out[..2], &[2, 1]);
        assert_eq!(&out[2..], &[7u8; 64][..]);
        let mut out = Vec::new();
        Assurance { bitfield: vec![true, true], assurer: 5, signature: [9; 64] }.encode(&mut out);
        assert_eq!(&out[..3], &[3, 5, 0]);
        assert_eq!(out.len(), 1 + 2 + 64);
    }

    /// A header with each optional part present or not.
    fn sample_header(epoch: Option<usize>, winners: Option<usize>, offenders: usize) -> Header {
        let mut k: u8 = 0;
        let mut next = || {
            k = k.wrapping_add(37);
            k
        };
        let mut hash = || {
            let mut h = [0u8; 32];
            for b in h.iter_mut() {
                *b = next();
            }
            h
        };
        Header {
            parent: hash(),
            prior_state_root: hash(),
            extrinsic_hash: hash(),
            slot: 0xfedc_ba98,
            epoch_mark: epoch.map(|n| EpochMark {
                entropy: hash(),
                tickets_entropy: hash(),
                validators: (0..n).map(|_| ValidatorKeys { bandersnatch: hash(), ed25519: hash() }).collect(),
            }),
            winners_mark: winners.map(|n| (0..n).map(|i| Ticket { id: hash(), attempt: i as u8 }).collect()),
            offenders_mark: (0..offenders).map(|_| hash()).collect(),
            author_index: 0xbeef,
            vrf_sig: [0xa5; 96],
            seal_sig: [0x5a; 96],
        }
    }

    fn enc<T: Encode>(x: &T) -> Vec<u8> {
        let mut out = Vec::new();
        x.encode(&mut out);
        out
    }

    const E: usize = 3;

    fn headers() -> Vec<Header> {
        let mut v = Vec::new();
        for epoch in [None, Some(0), Some(2)] {
            for winners in [None, Some(E)] {
                for offenders in [0, 2] {
                    v.push(sample_header(epoch, winners, offenders));
                }
            }
        }
        v
    }

    #[test]
    fn header_decode_round_trip() {
        for h in headers() {
            let bs = enc(&h);
            let d = decode_header(&bs, E).expect("an encoded header decodes");
            assert_eq!(enc(&d), bs);
            // At an offset, with octets after it: the same header and the offset after it.
            let mut padded = vec![9, 9];
            padded.extend_from_slice(&bs);
            padded.push(7);
            let (d, p) = header_at(&padded, 2, E).expect("decodes at an offset");
            assert_eq!(enc(&d), bs);
            assert_eq!(p, 2 + bs.len());
        }
    }

    /// Bounds checks (`bytes_at`, `fixed_at`, `byte_at`, `decode_nat`): every proper prefix fails.
    #[test]
    fn header_decode_rejects_truncated() {
        for h in headers() {
            let bs = enc(&h);
            for n in 0..bs.len() {
                assert!(decode_header(&bs[..n], E).is_none(), "prefix of length {n}");
            }
        }
    }

    /// The end check alone: an encoded header followed by one more octet.
    #[test]
    fn header_decode_rejects_trailing_octet() {
        let mut bs = enc(&sample_header(Some(1), Some(E), 1));
        assert!(header_at(&bs, 0, E).is_some());
        bs.push(0);
        assert!(decode_header(&bs, E).is_none());
        assert!(header_at(&bs, 0, E).is_some());
    }

    /// The epoch-marker discriminator check alone: 2 where 0 or 1 is expected (offset 100, after
    /// three hashes and the slot). With no marker the octets after it still parse as a header
    /// if the discriminator were read as 0.
    #[test]
    fn header_decode_rejects_bad_epoch_discriminator() {
        let mut bs = enc(&sample_header(None, None, 0));
        assert_eq!(bs[100], 0);
        bs[100] = 2;
        assert!(decode_header(&bs, E).is_none());
        bs[100] = 0;
        assert!(decode_header(&bs, E).is_some());
    }

    /// The winners-marker discriminator check alone: 2 where 0 or 1 is expected (offset 101, after
    /// an absent epoch marker).
    #[test]
    fn header_decode_rejects_bad_winners_discriminator() {
        let mut bs = enc(&sample_header(None, None, 0));
        assert_eq!(bs[101], 0);
        bs[101] = 2;
        assert!(decode_header(&bs, E).is_none());
        bs[101] = 0;
        assert!(decode_header(&bs, E).is_some());
    }

    /// The winners marker holds exactly `epoch_len` tickets: decoding with another length fails.
    #[test]
    fn header_decode_uses_epoch_len() {
        let bs = enc(&sample_header(None, Some(E), 0));
        assert!(decode_header(&bs, E).is_some());
        assert!(decode_header(&bs, E - 1).is_none());
        assert!(decode_header(&bs, E + 1).is_none());
    }

    /// `seq_len_at` rejects a length above the octets left, before reading any element.
    #[test]
    fn seq_len_rejects_length_beyond_input() {
        assert_eq!(seq_len_at(&[3, 0, 0, 0], 0), Some((3, 1)));
        assert_eq!(seq_len_at(&[4, 0, 0, 0], 0), None);
        // A large canonical length (2^32 + 1) with nothing after it.
        let mut bs = Vec::new();
        encode_nat((1u64 << 32) + 1, &mut bs);
        assert_eq!(seq_len_at(&bs, 0), None);
    }

    #[test]
    fn primitive_decoders() {
        let bs = [1u8, 2, 3, 4, 5];
        assert_eq!(byte_at(&bs, 4), Some((5, 5)));
        assert_eq!(byte_at(&bs, 5), None);
        assert_eq!(fixed_at(&bs, 1, 2), Some((0x0302, 3)));
        assert_eq!(fixed_at(&bs, 4, 2), None);
        assert_eq!(fixed_at(&bs, 6, 0), None);
        assert_eq!(bytes_at::<2>(&bs, 3), Some(([4, 5], 5)));
        assert_eq!(bytes_at::<2>(&bs, 4), None);
        assert_eq!(bytes_at::<0>(&bs, 5), Some(([], 5)));
        assert_eq!(bytes_at::<0>(&bs, 6), None);
    }

    // ---- Extrinsic and block decoders ----

    const C: usize = 2;

    fn hx(tag: u8) -> Hash {
        let mut x = [0u8; 32];
        x[0] = tag;
        x[31] = tag ^ 0x5a;
        x
    }

    /// A work report with a non-empty prerequisite set, lookup dictionary and trace, and digests with
    /// an `Ok` and an `Err` result.
    fn sample_report(core: u16) -> WorkReport {
        let digest = |result: WorkResult| WorkDigest {
            service: 0x0102_0304,
            code_hash: hx(1),
            payload_hash: hx(2),
            gas_limit: 0x1122_3344_5566_7788,
            result,
            gas_used: 300,
            import_count: 1,
            extrinsic_count: 2,
            extrinsic_size: 70_000,
            export_count: 0,
        };
        WorkReport {
            spec: AvailabilitySpec {
                package_hash: hx(3),
                bundle_length: 1234,
                erasure_root: hx(4),
                erasure_shards: 6,
                segment_root: hx(5),
                segment_count: 7,
            },
            context: RefineContext {
                anchor_hash: hx(6),
                anchor_slot: 8,
                anchor_state_root: hx(7),
                anchor_acc_out_log: hx(8),
                lookup_anchor_hash: hx(9),
                lookup_anchor_slot: 9,
                lookup_anchor_state_root: hx(10),
                prerequisites: HashSet::from_sorted(vec![hx(11), hx(12)]).unwrap(),
            },
            core,
            authorizer_hash: hx(13),
            auth_gas_used: 99,
            auth_trace: vec![1, 2, 3],
            segment_root_lookup: HashDict::from_sorted(vec![
                HashPair { key: hx(14), value: hx(15) },
                HashPair { key: hx(16), value: hx(17) },
            ])
            .unwrap(),
            digests: vec![digest(WorkResult::Ok(vec![4, 5])), digest(WorkResult::Err(WorkError::Big))],
        }
    }

    /// An extrinsic with every part non-empty.
    fn sample_extrinsic() -> Extrinsic {
        Extrinsic {
            tickets: vec![TicketProof { attempt: 1, proof: [0x33; 784] }],
            preimages: vec![
                Preimage { requester: 7, blob: vec![] },
                Preimage { requester: 8, blob: vec![1, 2, 3] },
            ],
            guarantees: vec![Guarantee {
                report: sample_report(1),
                slot: 42,
                credential: vec![Credential { validator: 3, signature: [0x44; 64] }],
            }],
            assurances: vec![Assurance { bitfield: vec![true, false], assurer: 2, signature: [0x55; 64] }],
            disputes: Disputes {
                verdicts: vec![Verdict {
                    target: hx(20),
                    age: 5,
                    votes: vec![
                        Judgment { valid: true, index: 0, signature: [0x66; 64] },
                        Judgment { valid: false, index: 1, signature: [0x67; 64] },
                    ],
                }],
                culprits: vec![Culprit { target: hx(21), key: hx(22), signature: [0x77; 64] }],
                faults: vec![Fault { target: hx(23), valid: true, key: hx(24), signature: [0x88; 64] }],
            },
        }
    }

    fn empty_extrinsic() -> Extrinsic {
        Extrinsic {
            tickets: vec![],
            preimages: vec![],
            guarantees: vec![],
            assurances: vec![],
            disputes: Disputes { verdicts: vec![], culprits: vec![], faults: vec![] },
        }
    }

    #[test]
    fn extrinsic_decode_round_trip() {
        for x in [empty_extrinsic(), sample_extrinsic()] {
            let bs = enc(&x);
            let d = decode_extrinsic(&bs, C).expect("an encoded extrinsic decodes");
            assert_eq!(enc(&d), bs);
            let mut padded = vec![9, 9, 9];
            padded.extend_from_slice(&bs);
            padded.push(7);
            let (d, p) = extrinsic_at(&padded, 3, C).expect("decodes at an offset");
            assert_eq!(enc(&d), bs);
            assert_eq!(p, 3 + bs.len());
        }
    }

    #[test]
    fn block_decode_round_trip() {
        for x in [empty_extrinsic, sample_extrinsic] {
            for h in headers() {
                let b = Block { header: h, extrinsic: x() };
                let bs = enc(&b);
                let d = decode_block(&bs, E, C).expect("an encoded block decodes");
                assert_eq!(enc(&d), bs);
            }
        }
    }

    /// Bounds checks: every proper prefix of an encoded extrinsic or block fails.
    #[test]
    fn extrinsic_decode_rejects_truncated() {
        let bs = enc(&sample_extrinsic());
        for n in 0..bs.len() {
            assert!(decode_extrinsic(&bs[..n], C).is_none(), "prefix of length {n}");
        }
        let bs = enc(&Block { header: sample_header(Some(1), Some(E), 1), extrinsic: sample_extrinsic() });
        for n in 0..bs.len() {
            assert!(decode_block(&bs[..n], E, C).is_none(), "prefix of length {n}");
        }
    }

    /// The end checks alone: one more octet after an encoded extrinsic or block.
    #[test]
    fn extrinsic_decode_rejects_trailing_octet() {
        let mut bs = enc(&sample_extrinsic());
        bs.push(0);
        assert!(extrinsic_at(&bs, 0, C).is_some());
        assert!(decode_extrinsic(&bs, C).is_none());
        let mut bs = enc(&Block { header: sample_header(None, None, 0), extrinsic: sample_extrinsic() });
        bs.push(0);
        assert!(block_at(&bs, 0, E, C).is_some());
        assert!(decode_block(&bs, E, C).is_none());
    }

    /// The assurance bit fields hold exactly `core_count` bits: 2 bits fit one octet, 9 need two.
    #[test]
    fn extrinsic_decode_uses_core_count() {
        let bs = enc(&sample_extrinsic());
        assert!(decode_extrinsic(&bs, C).is_some());
        assert!(decode_extrinsic(&bs, 9).is_none());
    }

    /// `var_at`'s length check alone: a length one more than the octets left.
    #[test]
    fn var_rejects_length_beyond_input() {
        assert_eq!(var_at(&[2, 1, 2], 0), Some((vec![1, 2], 3)));
        assert_eq!(var_at(&[3, 1, 2], 0), None);
    }

    /// `bool_at` alone: octets other than 0 and 1.
    #[test]
    fn bool_rejects_other_octets() {
        assert_eq!(bool_at(&[0], 0), Some((false, 1)));
        assert_eq!(bool_at(&[1], 0), Some((true, 1)));
        assert_eq!(bool_at(&[2], 0), None);
        assert_eq!(bool_at(&[255], 0), None);
    }

    /// `bits_at`'s padding check alone: a set bit past bit `n` in the last octet.
    #[test]
    fn bits_reject_set_padding() {
        assert_eq!(bits_at(&[0b0000_0011], 0, 2), Some((vec![true, true], 1)));
        assert_eq!(bits_at(&[0b0000_0111], 0, 2), None);
        assert_eq!(bits_at(&[0b1000_0000], 0, 7), None);
        // No padding when `n` is a multiple of 8: every bit is data.
        assert_eq!(bits_at(&[0xff], 0, 8).map(|r| r.1), Some(1));
        assert_eq!(bits_at(&[0xff, 0x01], 0, 9).map(|r| r.1), Some(2));
        assert_eq!(bits_at(&[0xff, 0x03], 0, 9), None);
    }

    /// `hash_set_at`'s order check alone: equal or descending elements.
    #[test]
    fn hash_set_rejects_unsorted() {
        let set = |a: u8, b: u8| {
            let mut v = vec![2];
            v.extend_from_slice(&hx(a));
            v.extend_from_slice(&hx(b));
            v
        };
        assert!(hash_set_at(&set(1, 2), 0).is_some());
        assert!(hash_set_at(&set(2, 2), 0).is_none());
        assert!(hash_set_at(&set(2, 1), 0).is_none());
    }

    /// `hash_dict_at`'s order check alone: equal or descending keys (values may be in any order).
    #[test]
    fn hash_dict_rejects_unsorted_keys() {
        let dict = |a: u8, b: u8| {
            let mut v = vec![2];
            v.extend_from_slice(&hx(a));
            v.extend_from_slice(&hx(9));
            v.extend_from_slice(&hx(b));
            v.extend_from_slice(&hx(1));
            v
        };
        assert!(hash_dict_at(&dict(1, 2), 0).is_some());
        assert!(hash_dict_at(&dict(2, 2), 0).is_none());
        assert!(hash_dict_at(&dict(2, 1), 0).is_none());
    }

    /// `work_result_at`'s discriminator check alone: 0 to 6 are results, 7 is not.
    #[test]
    fn work_result_rejects_bad_discriminator() {
        assert_eq!(work_result_at(&[0, 1, 9], 0).map(|r| r.1), Some(3));
        for k in 1..=6u8 {
            assert_eq!(work_result_at(&[k], 0).map(|r| r.1), Some(1));
        }
        assert!(work_result_at(&[7], 0).is_none());
    }

    /// `work_report_at`'s core check alone: a core index of 2^16 is rejected (the Rust core is a `u16`;
    /// jam-lean's decoder accepts it), 2^16 - 1 is accepted. The core index is the natural after the
    /// availability spec (104 octets) and the context (168 octets and the prerequisite set).
    #[test]
    fn work_report_rejects_wide_core() {
        let mut r = sample_report(0);
        r.context.prerequisites = HashSet::empty();
        let bs = enc(&r);
        let at = 104 + 168 + 1;
        assert_eq!(bs[at], 0);
        let with_core = |c: u64| {
            let mut v = bs[..at].to_vec();
            encode_nat(c, &mut v);
            v.extend_from_slice(&bs[at + 1..]);
            v
        };
        let ok = with_core(65535);
        let (d, p) = work_report_at(&ok, 0).expect("core 2^16 - 1 decodes");
        assert_eq!((d.core, p), (65535, ok.len()));
        assert!(work_report_at(&with_core(65536), 0).is_none());
    }

    // ---- Each rejection path of `decode_block`, on its own (negative tests) ----
    //
    // Each test starts from an encoded block that decodes, changes one thing so that exactly one
    // check of the decoder is the first (and only) one to reject it, asserts that `decode_block`
    // returns `None`, and shows the valid neighbour decodes. For the bounds checks, removing the check
    // turns the rejection into an out-of-bounds panic, which fails the test too.

    /// A block with every optional part present: epoch and winners markers, an offender, and an
    /// extrinsic with every part non-empty.
    fn full_block() -> Block {
        Block { header: sample_header(Some(1), Some(E), 1), extrinsic: sample_extrinsic() }
    }

    /// A block whose header has no markers and no offenders, so its fields sit at fixed offsets:
    /// the epoch discriminator at 100, the winners discriminator at 101.
    fn bare_block() -> Block {
        Block { header: sample_header(None, None, 0), extrinsic: sample_extrinsic() }
    }

    fn decodes(bs: &[u8]) -> bool {
        decode_block(bs, E, C).is_some()
    }

    /// The offset of the only occurrence of `pat` in `bs`.
    fn find1(bs: &[u8], pat: &[u8]) -> usize {
        let hits: Vec<usize> = (0..=bs.len() - pat.len()).filter(|&i| bs[i..i + pat.len()] == *pat).collect();
        assert_eq!(hits.len(), 1, "pattern occurs once");
        hits[0]
    }

    /// `bs` with the `n` octets at `at` replaced by `with`.
    fn splice(bs: &[u8], at: usize, n: usize, with: &[u8]) -> Vec<u8> {
        let mut v = bs[..at].to_vec();
        v.extend_from_slice(with);
        v.extend_from_slice(&bs[at + n..]);
        v
    }

    /// The offset of the guarantee's core index (a one-octet natural, 1) in an encoded block: just
    /// before the authorizer hash.
    fn core_offset(bs: &[u8]) -> usize {
        let at = find1(bs, &hx(13)) - 1;
        assert_eq!(bs[at], 1);
        at
    }

    /// `bytes_at`'s bounds check: the input ends inside the parent hash.
    #[test]
    fn block_rejects_truncated_hash() {
        let bs = enc(&full_block());
        assert!(decodes(&bs));
        assert!(!decodes(&bs[..10]));
    }

    /// `fixed_at`'s bounds check: the input ends inside the slot (octets 96 to 99).
    #[test]
    fn block_rejects_truncated_fixed() {
        let bs = enc(&full_block());
        assert!(decodes(&bs));
        assert!(!decodes(&bs[..98]));
    }

    /// `decode_nat`'s first bounds check (`pos >= len`): the input ends just before the epoch
    /// discriminator.
    #[test]
    fn block_rejects_missing_natural() {
        let bs = enc(&full_block());
        assert!(decodes(&bs));
        assert!(!decodes(&bs[..100]));
    }

    /// `byte_at`'s bounds check: the input ends just before the winners discriminator.
    #[test]
    fn block_rejects_missing_octet() {
        let bs = enc(&bare_block());
        assert!(decodes(&bs));
        assert!(!decodes(&bs[..101]));
    }

    /// `decode_nat`'s second bounds check: the input ends after the first octet of a three-octet
    /// natural (the core index 2^16 - 1).
    #[test]
    fn block_rejects_truncated_natural() {
        let bs = enc(&full_block());
        let at = core_offset(&bs);
        let bs = splice(&bs, at, 1, &nat(65535));
        assert!(decodes(&bs));
        assert!(!decodes(&bs[..at + 1]));
        assert!(!decodes(&bs[..at + 2]));
    }

    /// `bits_at`'s bounds check: with 9 cores the assurance's bit field takes two octets, and the input
    /// ends after the first. (The assurance count, 1, still fits the one octet left, so `seq_len_at`
    /// passes.)
    #[test]
    fn block_rejects_truncated_bits() {
        let mut b = full_block();
        b.extrinsic.assurances[0].bitfield = vec![true, false, false, false, false, false, false, false, true];
        let bs = enc(&b);
        let at = find1(&bs, &[0x55; 64]) - 4;
        assert_eq!(&bs[at..at + 2], &[0x01, 0x01]);
        assert!(decode_block(&bs, E, 9).is_some());
        assert!(decode_block(&bs[..at + 1], E, 9).is_none());
    }

    /// `var_at`'s length check: a preimage blob's length is one more than the octets left. (With the
    /// length one less than that, the blob would swallow the rest and a later check would reject.)
    #[test]
    fn block_rejects_blob_longer_than_input() {
        let bs = enc(&full_block());
        let at = find1(&bs, &[8, 0, 0, 0, 3, 1, 2, 3]) + 4;
        assert!(decodes(&bs));
        // Octets left after the new length prefix: bs.len() - 1 - at.
        let over = splice(&bs, at, 1, &nat((bs.len() - at) as u64));
        assert!(!decodes(&over));
        assert_eq!(var_at(&over, at), None);
        let exact = splice(&bs, at, 1, &nat((bs.len() - at - 1) as u64));
        assert!(var_at(&exact, at).is_some());
    }

    /// `decode_nat`'s canonicity check: the core index 1 written in two octets (`0x80 0x01`), which
    /// reads as 1 but is not E(1).
    #[test]
    fn block_rejects_non_canonical_natural() {
        let bs = enc(&full_block());
        let at = core_offset(&bs);
        assert!(decodes(&bs));
        assert!(!decodes(&splice(&bs, at, 1, &[0x80, 0x01])));
        // In the header: the epoch discriminator 0 written as `0x80 0x00`.
        let bs = enc(&bare_block());
        assert!(decodes(&bs));
        assert!(!decodes(&splice(&bs, 100, 1, &[0x80, 0x00])));
    }

    /// `epoch_mark_at`'s discriminator check: 2 where 0 or 1 is expected.
    #[test]
    fn block_rejects_bad_epoch_discriminator() {
        let mut bs = enc(&bare_block());
        assert_eq!(bs[100], 0);
        assert!(decodes(&bs));
        bs[100] = 2;
        assert!(!decodes(&bs));
    }

    /// `winners_mark_at`'s discriminator check: 2 where 0 or 1 is expected.
    #[test]
    fn block_rejects_bad_winners_discriminator() {
        let mut bs = enc(&bare_block());
        assert_eq!(bs[101], 0);
        assert!(decodes(&bs));
        bs[101] = 2;
        assert!(!decodes(&bs));
    }

    /// `bool_at`, in a judgment: the validity octet 2.
    #[test]
    fn block_rejects_bad_judgment_bool() {
        let mut bs = enc(&full_block());
        let at = find1(&bs, &[0x66; 64]) - 3;
        assert_eq!(bs[at], 1);
        bs[at] = 0;
        assert!(decodes(&bs));
        bs[at] = 2;
        assert!(!decodes(&bs));
    }

    /// `bool_at`, in a fault: the validity octet 2.
    #[test]
    fn block_rejects_bad_fault_bool() {
        let mut bs = enc(&full_block());
        let at = find1(&bs, &hx(24)) - 1;
        assert_eq!(bs[at], 1);
        bs[at] = 0;
        assert!(decodes(&bs));
        bs[at] = 2;
        assert!(!decodes(&bs));
    }

    /// `bits_at`'s padding check: the assurance's bit field (2 bits) with bit 2 set.
    #[test]
    fn block_rejects_set_padding_bit() {
        let mut bs = enc(&full_block());
        let at = find1(&bs, &[0x55; 64]) - 3;
        assert_eq!(bs[at], 0b01);
        bs[at] = 0b11;
        assert!(decodes(&bs));
        bs[at] = 0b101;
        assert!(!decodes(&bs));
    }

    /// The block with the guarantee's report replaced by `f` applied to it.
    fn with_report(f: impl FnOnce(&mut WorkReport)) -> Vec<u8> {
        let mut b = full_block();
        f(&mut b.extrinsic.guarantees[0].report);
        enc(&b)
    }

    /// `HashSet::from_sorted`'s order check (in `hash_set_at`): the prerequisites equal or descending.
    /// The encoder writes the field as it is; the set is built here without its constructor.
    #[test]
    fn block_rejects_unsorted_prerequisites() {
        assert!(decodes(&with_report(|r| r.context.prerequisites = HashSet(vec![hx(11), hx(12)]))));
        assert!(!decodes(&with_report(|r| r.context.prerequisites = HashSet(vec![hx(12), hx(11)]))));
        assert!(!decodes(&with_report(|r| r.context.prerequisites = HashSet(vec![hx(11), hx(11)]))));
    }

    /// `HashDict::from_sorted`'s order check (in `hash_dict_at`): the lookup keys equal or descending.
    #[test]
    fn block_rejects_unsorted_lookup_keys() {
        let d = |a: u8, b: u8| HashDict(vec![pair(hx(a), hx(15)), pair(hx(b), hx(17))]);
        assert!(decodes(&with_report(|r| r.segment_root_lookup = d(14, 16))));
        assert!(!decodes(&with_report(|r| r.segment_root_lookup = d(16, 14))));
        assert!(!decodes(&with_report(|r| r.segment_root_lookup = d(14, 14))));
    }

    /// `work_result_at`'s discriminator check: the second digest's result (`Big`, 6) changed to 7.
    #[test]
    fn block_rejects_bad_work_result() {
        let bs = enc(&full_block());
        let gas = 0x1122_3344_5566_7788u64.to_le_bytes();
        let hits: Vec<usize> = (0..=bs.len() - 8).filter(|&i| bs[i..i + 8] == gas).collect();
        assert_eq!(hits.len(), 2);
        let at = hits[1] + 8;
        assert_eq!(bs[at], 6);
        assert!(decodes(&bs));
        assert!(!decodes(&splice(&bs, at, 1, &[7])));
    }

    /// `work_report_at`'s core check: the core index 2^16 (jam-lean accepts it; the Rust core is a `u16`).
    #[test]
    fn block_rejects_wide_core() {
        let bs = enc(&full_block());
        let at = core_offset(&bs);
        let ok = splice(&bs, at, 1, &nat(65535));
        assert_eq!(decode_block(&ok, E, C).map(|b| b.extrinsic.guarantees[0].report.core), Some(65535));
        assert!(!decodes(&splice(&bs, at, 1, &nat(65536))));
    }

    /// `decode_block`'s end check: one octet after an encoded block (the header and extrinsic decode).
    #[test]
    fn block_rejects_trailing_octet_full() {
        let mut bs = enc(&full_block());
        assert!(decodes(&bs));
        bs.push(0);
        assert!(block_at(&bs, 0, E, C).is_some());
        assert!(!decodes(&bs));
    }

    // ---- mutation triage (docs/audits/2026-12-mutation-triage.md) ----

    #[test]
    fn avail_assignment_encodes_guarantee_then_time() {
        let g = Guarantee { report: sample_report(3), slot: 9, credential: vec![] };
        let mut want = Vec::new();
        g.encode(&mut want);
        want.extend_from_slice(&0x0102_0304u32.to_le_bytes());
        let a = AvailAssignment { guarantee: g, time: 0x0102_0304 };
        let mut got = Vec::new();
        a.encode(&mut got);
        assert_eq!(got, want);
    }

    #[test]
    fn fixed_at_bounds_are_exact() {
        assert_eq!(fixed_at(&[1, 2], 0, 2), Some((0x0201, 2)));
        assert_eq!(fixed_at(&[1, 2], 2, 0), Some((0, 2)));
        assert_eq!(fixed_at(&[1, 2], 1, 2), None);
        assert_eq!(fixed_at(&[1, 2], 3, 0), None);
    }

    #[test]
    fn bits_at_bounds_are_exact() {
        assert_eq!(bits_at(&[1], 1, 0), Some((vec![], 1)));
        assert_eq!(bits_at(&[1], 2, 0), None);
        assert_eq!(bits_at(&[1], 0, 16), None);
        assert_eq!(bits_at(&[1, 2], 1, 16), None);
        assert_eq!(bits_at(&[1, 2], 1, 8), Some((vec![false, true, false, false, false, false, false, false], 2)));
    }
}
