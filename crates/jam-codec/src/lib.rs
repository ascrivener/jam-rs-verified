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

/// An imported segment $(h, i)$: its root and its index $i < 2^{15}$.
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

/// A validator's keys in the epoch marker: Bandersnatch and Ed25519.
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
            let y = x >> (x % 64);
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
            let y = x >> (x % 64);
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
            let y = x >> (x % 64);
            for l in 0..12usize {
                let r: Vec<u8> = (0..l)
                    .map(|k| ((y as u128 >> (8 * k as u32)) & 0xff) as u8)
                    .collect();
                assert_eq!(fixed(l, y), r);
            }
        }
    }
}
