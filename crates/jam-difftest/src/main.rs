//! Differential tests of the Rust crates against the executable Lean that Aeneas generates from
//! them (`lean/DiffTest.lean`).
//!
//! This binary runs the Rust functions on boundary and pseudo-random inputs and writes one line per
//! case: the function, its inputs and the Rust output, octets in hex (`-` for none). The Lean side
//! runs the generated function on the same inputs and fails on any difference. The proofs relate
//! the generated Lean to jam-lean; these tests check, empirically, that the generated Lean behaves
//! like the compiled Rust, i.e. they exercise the trusted base (rustc, Charon, Aeneas and its
//! standard-library models).
//!
//! Usage: `cargo run -p jam-difftest -- [N]` (N random cases per function, default 20000).

use std::fmt::Write as _;
use std::io::{self, BufWriter, Write};

/// A fixed-seed 64-bit LCG (Knuth's MMIX constants), so the cases are reproducible.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    /// A value whose bit length is spread over 0..=64, so small and large values both occur.
    fn spread(&mut self) -> u64 {
        let x = self.next();
        match self.next() % 65 {
            64 => 0,
            s => x >> s,
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    let mut s = String::with_capacity(2 * bytes.len());
    for b in bytes {
        write!(s, "{b:02x}").unwrap();
    }
    s
}

/// `encode_fixed <l> <x> <prefix> <output>`: `output` is `prefix` after `encode_fixed(l, x, _)`.
fn encode_fixed_case(w: &mut impl Write, l: usize, x: u64, prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_fixed(l, x, &mut out);
    writeln!(w, "encode_fixed {l} {x} {} {}", hex(prefix), hex(&out))
}

/// Comma-separated decimals; `-` for none.
fn nums(xs: &[u32]) -> String {
    if xs.is_empty() {
        return "-".to_string();
    }
    let v: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    v.join(",")
}

/// `shuffle <s> <r> <output>`: `output` is `jam_shuffle::shuffle(s, r)`, all `u32` lists.
fn shuffle_case(w: &mut impl Write, s: &[u32], r: &[u32]) -> io::Result<()> {
    let out = jam_shuffle::shuffle(s.to_vec(), r);
    writeln!(w, "shuffle {} {} {}", nums(s), nums(r), nums(&out))
}

/// `encode_nat <x> <prefix> <output>`: `output` is `prefix` after `encode_nat(x, _)`.
fn encode_nat_case(w: &mut impl Write, x: u64, prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_nat(x, &mut out);
    writeln!(w, "encode_nat {x} {} {}", hex(prefix), hex(&out))
}

/// `encode_var <b> <prefix> <output>`: `output` is `prefix` after `encode_var(b, _)`.
fn encode_var_case(w: &mut impl Write, b: &[u8], prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_var(b, &mut out);
    writeln!(w, "encode_var {} {} {}", hex(b), hex(prefix), hex(&out))
}

/// `encode_var_seq_u32 <xs> <prefix> <output>`, `xs` comma-separated (`-` if empty): `output` is
/// `prefix` after `encode_var_seq(xs, _)` with the `u32` instance of `Encode`.
fn encode_var_seq_u32_case(w: &mut impl Write, xs: &[u32], prefix: &[u8]) -> io::Result<()> {
    let mut out = prefix.to_vec();
    jam_codec::encode_var_seq(xs, &mut out);
    let list = if xs.is_empty() {
        "-".to_string()
    } else {
        xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    };
    writeln!(w, "encode_var_seq_u32 {list} {} {}", hex(prefix), hex(&out))
}

/// `decode_nat <bs> <pos> <result>`: `result` is `x,next` or `-` for `decode_nat(bs, pos)`.
fn decode_nat_case(w: &mut impl Write, bs: &[u8], pos: usize) -> io::Result<()> {
    let r = match jam_codec::decode_nat(bs, pos) {
        Some((x, p)) => format!("{x},{p}"),
        None => "-".to_string(),
    };
    writeln!(w, "decode_nat {} {pos} {r}", hex(bs))
}

/// A random work digest and its fields as text: `<service> <code_hash> <payload_hash> <gas_limit>
/// <result> <gas_used> <imports> <extrinsic_count> <extrinsic_size> <exports>`, `result` being
/// `ok:<hex>` or `err:<1..6>`.
fn gen_work_digest(rng: &mut Lcg) -> (jam_codec::WorkDigest, Vec<String>) {
    use jam_codec::{WorkDigest, WorkError, WorkResult};
    let mut hash = || -> [u8; 32] { core::array::from_fn(|_| rng.next() as u8) };
    let code_hash = hash();
    let payload_hash = hash();
    let k = rng.next() % 7;
    let (result, rtext) = if k == 0 {
        let o: Vec<u8> = (0..(rng.next() % 300) as usize).map(|_| rng.next() as u8).collect();
        let t = format!("ok:{}", hex(&o));
        (WorkResult::Ok(o), t)
    } else {
        let e = match k {
            1 => WorkError::OutOfGas,
            2 => WorkError::Panic,
            3 => WorkError::BadExports,
            4 => WorkError::Oversize,
            5 => WorkError::Bad,
            _ => WorkError::Big,
        };
        (WorkResult::Err(e), format!("err:{k}"))
    };
    let d = WorkDigest {
        service: rng.next() as u32,
        code_hash,
        payload_hash,
        gas_limit: rng.next(),
        result,
        gas_used: rng.spread(),
        import_count: rng.spread(),
        extrinsic_count: rng.spread(),
        extrinsic_size: rng.spread(),
        export_count: rng.spread(),
    };
    let f = vec![
        d.service.to_string(),
        hex(&d.code_hash),
        hex(&d.payload_hash),
        d.gas_limit.to_string(),
        rtext,
        d.gas_used.to_string(),
        d.import_count.to_string(),
        d.extrinsic_count.to_string(),
        d.extrinsic_size.to_string(),
        d.export_count.to_string(),
    ];
    (d, f)
}

/// `work_digest <fields> <output>`: `output` is the encoding of that digest.
fn work_digest_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    use jam_codec::Encode;
    let (d, f) = gen_work_digest(rng);
    let mut out = Vec::new();
    d.encode(&mut out);
    writeln!(w, "work_digest {} {}", f.join(" "), hex(&out))
}

/// A random refinement context and its fields as text: `<a> <n> <s> <b> <l> <t> <r> <p>`, `p` the
/// prerequisites as comma-separated hex (`-` if none), strictly ascending.
fn gen_refine_context(rng: &mut Lcg) -> (jam_codec::RefineContext, Vec<String>) {
    use jam_codec::{HashSet, RefineContext};
    let np = (rng.next() % 5) as usize;
    let mut hash = || -> [u8; 32] { core::array::from_fn(|_| rng.next() as u8) };
    let (a, s, b, l, r) = (hash(), hash(), hash(), hash(), hash());
    let mut p: Vec<[u8; 32]> = (0..np).map(|_| hash()).collect();
    p.sort();
    p.dedup();
    let ps = if p.is_empty() {
        "-".to_string()
    } else {
        p.iter().map(|h| hex(h)).collect::<Vec<_>>().join(",")
    };
    let x = RefineContext {
        anchor_hash: a,
        anchor_slot: rng.next() as u32,
        anchor_state_root: s,
        anchor_acc_out_log: b,
        lookup_anchor_hash: l,
        lookup_anchor_slot: rng.next() as u32,
        lookup_anchor_state_root: r,
        prerequisites: HashSet::from_sorted(p).unwrap(),
    };
    let f = vec![
        hex(&a),
        x.anchor_slot.to_string(),
        hex(&s),
        hex(&b),
        hex(&l),
        x.lookup_anchor_slot.to_string(),
        hex(&r),
        ps,
    ];
    (x, f)
}

/// `refine_context <fields> <output>`: `output` is the context's encoding.
fn refine_context_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    use jam_codec::Encode;
    let (x, f) = gen_refine_context(rng);
    let mut out = Vec::new();
    x.encode(&mut out);
    writeln!(w, "refine_context {} {}", f.join(" "), hex(&out))
}

/// `work_report <spec> <context> <core> <a> <g> <trace> <lookup> <digests> <output>`: `spec` and
/// `context` are their fields joined by `/`; `lookup` is comma-separated `<key>:<value>` (`-` if
/// none), keys strictly ascending; `digests` is comma-separated digests, fields joined by `/`
/// (`-` if none).
fn work_report_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    use jam_codec::{AvailabilitySpec, Encode, HashDict, HashPair, WorkReport};
    let hash = |rng: &mut Lcg| -> [u8; 32] { core::array::from_fn(|_| rng.next() as u8) };
    let spec = AvailabilitySpec {
        package_hash: hash(rng),
        bundle_length: rng.next() as u32,
        erasure_root: hash(rng),
        erasure_shards: rng.next() as u16,
        segment_root: hash(rng),
        segment_count: rng.next() as u16,
    };
    let sf = [
        hex(&spec.package_hash),
        spec.bundle_length.to_string(),
        hex(&spec.erasure_root),
        spec.erasure_shards.to_string(),
        hex(&spec.segment_root),
        spec.segment_count.to_string(),
    ]
    .join("/");
    let (context, cf) = gen_refine_context(rng);
    let mut keys: Vec<[u8; 32]> = (0..(rng.next() % 4) as usize).map(|_| hash(rng)).collect();
    keys.sort();
    keys.dedup();
    let pairs: Vec<HashPair> =
        keys.into_iter().map(|k| HashPair { key: k, value: hash(rng) }).collect();
    let lf = if pairs.is_empty() {
        "-".to_string()
    } else {
        let v: Vec<String> =
            pairs.iter().map(|p| format!("{}:{}", hex(&p.key), hex(&p.value))).collect();
        v.join(",")
    };
    let mut digests = Vec::new();
    let mut dfs = Vec::new();
    for _ in 0..(rng.next() % 3) {
        let (d, f) = gen_work_digest(rng);
        digests.push(d);
        dfs.push(f.join("/"));
    }
    let df = if dfs.is_empty() { "-".to_string() } else { dfs.join(",") };
    let trace: Vec<u8> = (0..(rng.next() % 100) as usize).map(|_| rng.next() as u8).collect();
    let r = WorkReport {
        spec,
        context,
        core: rng.next() as u16,
        authorizer_hash: hash(rng),
        auth_gas_used: rng.spread(),
        auth_trace: trace,
        segment_root_lookup: HashDict::from_sorted(pairs).unwrap(),
        digests,
    };
    let mut out = Vec::new();
    r.encode(&mut out);
    writeln!(
        w,
        "work_report {sf} {} {} {} {} {} {lf} {df} {}",
        cf.join("/"),
        r.core,
        hex(&r.authorizer_hash),
        r.auth_gas_used,
        hex(&r.auth_trace),
        hex(&out)
    )
}

/// `work_item <s> <c> <g> <a> <e> <payload> <imports> <extrinsics> <output>`: imports as
/// comma-separated `r:<hash>:<i>` or `p:<hash>:<i>`, extrinsics as `<hash>:<len>` (`-` if none).
fn work_item_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    use jam_codec::{Encode, ExtrinsicSpec, ImportSpec, SegmentRoot, WorkItem};
    let hash = |rng: &mut Lcg| -> [u8; 32] { core::array::from_fn(|_| rng.next() as u8) };
    let code_hash = hash(rng);
    let payload: Vec<u8> = (0..(rng.next() % 200) as usize).map(|_| rng.next() as u8).collect();
    let imports: Vec<ImportSpec> = (0..(rng.next() % 4) as usize)
        .map(|_| {
            let h = hash(rng);
            let index = (rng.next() % 32768) as u16;
            let root = if rng.next() % 2 == 0 { SegmentRoot::Root(h) } else { SegmentRoot::Package(h) };
            ImportSpec { root, index }
        })
        .collect();
    let extrinsics: Vec<ExtrinsicSpec> = (0..(rng.next() % 4) as usize)
        .map(|_| ExtrinsicSpec { hash: hash(rng), len: rng.next() as u32 })
        .collect();
    let item = WorkItem {
        service: rng.next() as u32,
        code_hash,
        payload,
        refine_gas_limit: rng.next(),
        accumulate_gas_limit: rng.next(),
        export_count: rng.next() as u16,
        import_segments: imports,
        extrinsics,
    };
    let mut out = Vec::new();
    item.encode(&mut out);
    let list = |v: Vec<String>| if v.is_empty() { "-".to_string() } else { v.join(",") };
    let is = list(
        item.import_segments
            .iter()
            .map(|x| match &x.root {
                SegmentRoot::Root(h) => format!("r:{}:{}", hex(h), x.index),
                SegmentRoot::Package(h) => format!("p:{}:{}", hex(h), x.index),
            })
            .collect(),
    );
    let xs = list(item.extrinsics.iter().map(|x| format!("{}:{}", hex(&x.hash), x.len)).collect());
    writeln!(
        w,
        "work_item {} {} {} {} {} {} {is} {xs} {}",
        item.service,
        hex(&item.code_hash),
        item.refine_gas_limit,
        item.accumulate_gas_limit,
        item.export_count,
        hex(&item.payload),
        hex(&out)
    )
}

/// `header <parent> <prior_state_root> <extrinsic_hash> <slot> <epoch> <winners> <offenders>
/// <author> <vrf> <seal> <output>`: `epoch` is `-` or `<entropy>/<tickets_entropy>/<keys>` with
/// `keys` comma-separated `<bandersnatch>:<ed25519>` (`-` if none); `winners` is `-` for none or
/// `w` then comma-separated `:<id>:<attempt>`; `offenders` comma-separated hex (`-` if none).
fn header_case(w: &mut impl Write, rng: &mut Lcg) -> io::Result<()> {
    use jam_codec::{Encode, EpochMark, Header, Ticket, ValidatorKeys};
    let hash = |rng: &mut Lcg| -> [u8; 32] { core::array::from_fn(|_| rng.next() as u8) };
    let sig = |rng: &mut Lcg| -> [u8; 96] { core::array::from_fn(|_| rng.next() as u8) };
    let list = |v: Vec<String>| if v.is_empty() { "-".to_string() } else { v.join(",") };
    let (epoch_mark, et) = if rng.next() % 2 == 0 {
        (None, "-".to_string())
    } else {
        let m = EpochMark {
            entropy: hash(rng),
            tickets_entropy: hash(rng),
            validators: (0..(rng.next() % 4) as usize)
                .map(|_| ValidatorKeys { bandersnatch: hash(rng), ed25519: hash(rng) })
                .collect(),
        };
        let ks = list(
            m.validators
                .iter()
                .map(|k| format!("{}:{}", hex(&k.bandersnatch), hex(&k.ed25519)))
                .collect(),
        );
        let t = format!("{}/{}/{ks}", hex(&m.entropy), hex(&m.tickets_entropy));
        (Some(m), t)
    };
    let (winners_mark, wt) = if rng.next() % 2 == 0 {
        (None, "-".to_string())
    } else {
        let ts: Vec<Ticket> = (0..(rng.next() % 4) as usize)
            .map(|_| Ticket { id: hash(rng), attempt: rng.next() as u8 })
            .collect();
        let t: String = ts.iter().map(|t| format!(":{}:{}", hex(&t.id), t.attempt)).collect();
        (Some(ts), format!("w{t}"))
    };
    let offenders: Vec<[u8; 32]> = (0..(rng.next() % 3) as usize).map(|_| hash(rng)).collect();
    let ot = list(offenders.iter().map(|h| hex(h)).collect());
    let h = Header {
        parent: hash(rng),
        prior_state_root: hash(rng),
        extrinsic_hash: hash(rng),
        slot: rng.next() as u32,
        epoch_mark,
        winners_mark,
        offenders_mark: offenders,
        author_index: rng.next() as u16,
        vrf_sig: sig(rng),
        seal_sig: sig(rng),
    };
    let mut out = Vec::new();
    h.encode(&mut out);
    writeln!(
        w,
        "header {} {} {} {} {et} {wt} {ot} {} {} {} {}",
        hex(&h.parent),
        hex(&h.prior_state_root),
        hex(&h.extrinsic_hash),
        h.slot,
        h.author_index,
        hex(&h.vrf_sig),
        hex(&h.seal_sig),
        hex(&out)
    )
}

fn main() -> io::Result<()> {
    let n: usize = std::env::args().nth(1).map_or(20_000, |s| s.parse().expect("N"));
    let mut w = BufWriter::new(io::stdout().lock());
    let mut rng = Lcg(0x6a61_6d2d_7273_2d76); // "jam-rs-v"

    // Boundaries: every length up to 17 against 0, 1, 2^k ± 1 and u64::MAX.
    let mut xs = vec![0u64, 1, u64::MAX];
    for k in 1..64 {
        xs.extend([(1u64 << k) - 1, 1u64 << k, (1u64 << k) + 1]);
    }
    for l in 0..=17 {
        for &x in &xs {
            encode_fixed_case(&mut w, l, x, &[])?;
        }
    }
    for &x in &xs {
        encode_nat_case(&mut w, x, &[])?;
    }
    // Random lengths, values and non-empty prefixes.
    for _ in 0..n {
        let l = (rng.next() % 20) as usize;
        let x = rng.spread();
        let plen = (rng.next() % 4) as usize;
        let prefix: Vec<u8> = (0..plen).map(|_| rng.next() as u8).collect();
        encode_fixed_case(&mut w, l, x, &prefix)?;
        encode_nat_case(&mut w, rng.spread(), &prefix)?;
    }
    // Octet strings and u32 sequences, including lengths across the 1- and 2-octet prefix bounds.
    for len in [0usize, 1, 2, 127, 128, 129, 300, 16383, 16384] {
        let b: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        encode_var_case(&mut w, &b, &[])?;
        let xs: Vec<u32> = (0..len.min(300)).map(|_| rng.next() as u32).collect();
        encode_var_seq_u32_case(&mut w, &xs, &[])?;
    }
    // Decoding: valid encodings at an offset, truncations, single-octet changes and random octets.
    for &x in &xs {
        let mut bs = vec![0x5a];
        jam_codec::encode_nat(x, &mut bs);
        for cut in 0..=bs.len() {
            decode_nat_case(&mut w, &bs[..cut], 1)?;
        }
    }
    for _ in 0..n / 2 {
        let mut bs: Vec<u8> = (0..(rng.next() % 3) as usize).map(|_| rng.next() as u8).collect();
        let pos = bs.len();
        jam_codec::encode_nat(rng.spread(), &mut bs);
        if rng.next() % 2 == 0 {
            let k = pos + (rng.next() as usize % (bs.len() - pos));
            bs[k] ^= 1 << (rng.next() % 8);
        }
        decode_nat_case(&mut w, &bs, pos)?;
        let junk: Vec<u8> = (0..(rng.next() % 11) as usize).map(|_| rng.next() as u8).collect();
        decode_nat_case(&mut w, &junk, 0)?;
    }
    for _ in 0..n / 10 {
        work_digest_case(&mut w, &mut rng)?;
        refine_context_case(&mut w, &mut rng)?;
        work_item_case(&mut w, &mut rng)?;
        work_report_case(&mut w, &mut rng)?;
        header_case(&mut w, &mut rng)?;
    }
    for _ in 0..n / 10 {
        let plen = (rng.next() % 4) as usize;
        let prefix: Vec<u8> = (0..plen).map(|_| rng.next() as u8).collect();
        let len = (rng.next() % 200) as usize;
        let b: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
        encode_var_case(&mut w, &b, &prefix)?;
        let xs: Vec<u32> = (0..len % 40).map(|_| rng.spread() as u32).collect();
        encode_var_seq_u32_case(&mut w, &xs, &prefix)?;
    }

    // shuffle: lengths 0..=40 over [0, 1, ...]; entropy that is short, exact or long, with values
    // near 0, near the lengths and near u32::MAX.
    for _ in 0..n / 10 {
        let len = (rng.next() % 41) as usize;
        let s: Vec<u32> = (0..len as u32).collect();
        let rlen = match rng.next() % 4 {
            0 => (rng.next() % (len as u64 + 1)) as usize,
            1 => len,
            _ => len + (rng.next() % 5) as usize,
        };
        let r: Vec<u32> = (0..rlen)
            .map(|_| match rng.next() % 3 {
                0 => (rng.next() % 50) as u32,
                1 => u32::MAX - (rng.next() % 50) as u32,
                _ => rng.next() as u32,
            })
            .collect();
        shuffle_case(&mut w, &s, &r)?;
    }
    w.flush()
}
