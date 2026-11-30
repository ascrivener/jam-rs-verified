//! The davxy codec vectors (tag v0.8.0, as pinned in jam-lean) against the Rust encoders: for each
//! vector of a type implemented so far, build the term from the JSON, encode it, and compare with
//! the `.bin`, for the tiny and the full chain.

use jam_codec::Encode;
use jam_vectors::{codec_dir, header, refine_context, work_digest, work_item, work_report, Json};
use std::fs;

fn check<T: Encode>(name: &str, build: impl Fn(&Json) -> T) {
    for chain in ["tiny", "full"] {
        let dir = codec_dir(chain);
        let json = fs::read_to_string(dir.join(format!("{name}.json"))).unwrap();
        let bin = fs::read(dir.join(format!("{name}.bin"))).unwrap();
        let term = build(&Json::parse(&json).unwrap());
        let mut out = Vec::new();
        term.encode(&mut out);
        assert_eq!(out, bin, "{chain}/{name}: encoding differs from the .bin");
    }
}

#[test]
fn work_result_0() {
    check("work_result_0", work_digest);
}

#[test]
fn work_result_1() {
    check("work_result_1", work_digest);
}

#[test]
fn refine_context_vector() {
    check("refine_context", refine_context);
}

#[test]
fn work_item_vector() {
    check("work_item", work_item);
}

#[test]
fn work_report_vector() {
    check("work_report", work_report);
}

#[test]
fn header_0() {
    check("header_0", header);
}

#[test]
fn header_1() {
    check("header_1", header);
}
