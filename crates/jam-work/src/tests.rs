use super::*;

/// Full-like parameters for the encoding tests. Not jam-lean's `Params.full`: 𝖶_A and 𝖶_I differ
/// (64,000 and 13,794,305 here; docs/findings.md R2).
fn params() -> Params {
    Params {
        item_deposit: 10, byte_deposit: 1, base_deposit: 100, core_count: 341, expunge_period: 19200,
        epoch_len: 600, report_acc_gas: 10_000_000, package_auth_gas: 50_000_000,
        package_ref_gas: 5_000_000_000, block_acc_gas: 3_500_000_000, recent_history_len: 8,
        max_package_items: 16, max_report_deps: 8, max_block_tickets: 16, max_lookup_anchor_age: 14_400,
        auth_pool_size: 8, slot_seconds: 6, auth_queue_size: 80, rotation_period: 10,
        max_package_xts: 128, assurance_timeout: 5, max_auth_code_size: 64_000,
        max_input_size: 13_794_305, max_service_code_size: 4_000_000, max_package_imports: 3072,
        max_report_var_size: 49_152, memo_size: 128, max_package_exports: 3072, epoch_tail_start: 500,
    }
}

#[test]
fn params_encoding_layout() {
    let mut out = Vec::new();
    params().encode(&mut out);
    // 3·8 + 2 + 2·4 + 4·8 + 4·2 + 4 + 6·2 + 8·4 octets
    assert_eq!(out.len(), 24 + 2 + 8 + 32 + 8 + 4 + 12 + 32);
    assert_eq!(&out[0..8], &10u64.to_le_bytes());
    assert_eq!(&out[24..26], &341u16.to_le_bytes());
    assert_eq!(&out[out.len() - 4..], &500u32.to_le_bytes());
}

#[test]
fn params_two_octet_fields_truncate() {
    let mut p = params();
    p.core_count = 0x1_0005;
    let mut out = Vec::new();
    p.encode(&mut out);
    assert_eq!(&out[24..26], &[5, 0]);
}

#[test]
fn deferred_transfer_encoding() {
    let x = DeferredTransfer { source: 1, dest: 2, dest_supervisor: true, amount: 3, memo: vec![9; 4], gas: 5 };
    let mut out = Vec::new();
    x.encode(&mut out);
    let mut want = vec![1, 1, 0, 0, 0, 2, 0, 0, 0, 1];
    want.extend_from_slice(&3u64.to_le_bytes());
    want.extend_from_slice(&[9; 4]);
    want.extend_from_slice(&5u64.to_le_bytes());
    assert_eq!(out, want);
    let mut out2 = Vec::new();
    AccumulateInput::Transfer(DeferredTransfer { dest_supervisor: false, ..x }).encode(&mut out2);
    assert_eq!(out2[9], 0);
}

#[test]
fn operand_encoding() {
    let o = OperandTuple {
        package_hash: [1; 32], segment_root: [2; 32], authorizer: [3; 32], payload_hash: [4; 32],
        gas_limit: 200, auth_trace: vec![7, 8], result: WorkResult::Ok(vec![5]),
    };
    let mut out = Vec::new();
    AccumulateInput::Operand(o).encode(&mut out);
    assert_eq!(out[0], 0);
    assert_eq!(&out[1..33], &[1; 32]);
    assert_eq!(&out[97..129], &[4; 32]);
    // ℰ(200) = [0x80, 200]
    assert_eq!(&out[129..131], &[0x80, 200]);
    // O(ok [5]) = 0, ↕[5]
    assert_eq!(&out[131..134], &[0, 1, 5]);
    // ↕t
    assert_eq!(&out[134..], &[2, 7, 8]);
}

#[test]
fn transfer_clone_copies_every_field() {
    let t = DeferredTransfer { source: 1, dest: 2, dest_supervisor: true, amount: 3, memo: vec![4, 5], gas: 6 };
    let mut c = t.clone();
    let (mut a, mut b) = (Vec::new(), Vec::new());
    t.encode(&mut a);
    c.encode(&mut b);
    assert_eq!(a, b);
    c.memo.push(7);
    assert_eq!(t.memo, vec![4, 5]);
}
