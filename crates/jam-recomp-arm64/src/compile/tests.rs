use super::*;

/// The blob of a program with code `c`, opcode mask `k` and an empty jump table.
fn blob(c: &[u8], k: &[bool]) -> Vec<u8> {
    assert!(c.len() < 128);
    let mut b = vec![0u8, 0u8, c.len() as u8];
    b.extend_from_slice(c);
    let mut byte = 0u8;
    for (n, &m) in k.iter().enumerate() {
        if m {
            byte |= 1 << (n % 8);
        }
        if n % 8 == 7 {
            b.push(byte);
            byte = 0;
        }
    }
    if k.len() % 8 != 0 {
        b.push(byte);
    }
    b
}

#[test]
fn unparsable_blob_gives_stubs_only() {
    let m = compile(&[0xff]);
    assert_eq!(m.code.len(), 4 * templates::stubs_len());
    assert!(m.entry_l.is_empty() && m.entry_c.is_empty() && m.djump.is_empty());
}

#[test]
fn blob_failing_v_blob_gives_stubs_only() {
    // `fallthrough` (opcode 1) as the only instruction: valid, but the walk ends without a
    // terminator? `fallthrough` is a terminator, so use `unlikely` (opcode 2), which is not.
    let m = compile(&blob(&[2], &[true]));
    assert!(m.entry_l.is_empty());
    assert_eq!(m.code.len(), 4 * templates::stubs_len());
}

#[test]
fn single_trap() {
    let m = compile(&blob(&[0], &[true]));
    let s = 4 * templates::stubs_len() as u64;
    let t = 4 * templates::len(&Instr::NoArgs(jam_pvm::instr::NoArgsOp::Trap), true) as u64;
    assert_eq!(m.entry_l, vec![s]);
    assert_eq!(m.entry_c, vec![s + t]);
    let n = templates::stubs_len() + templates::charge_len(true)
        + templates::len(&Instr::NoArgs(jam_pvm::instr::NoArgsOp::Trap), true);
    assert_eq!(m.code.len(), 4 * n);
}

#[test]
fn non_instruction_index_is_panic_stub() {
    // `load_imm_64 r0, x` (opcode 20, 10 octets) then `trap`: indices 1..9 are not starts.
    let mut c = vec![20u8, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    c.push(0);
    let mut k = vec![false; 11];
    k[0] = true;
    k[10] = true;
    let m = compile(&blob(&c, &k));
    let panic = m.stubs.panic;
    for i in 1..10 {
        assert_eq!(m.entry_l[i], panic);
        assert_eq!(m.entry_c[i], panic);
    }
    assert_ne!(m.entry_l[0], panic);
    assert_ne!(m.entry_l[10], panic);
    // Templates are contiguous: `load_imm_64` (not a terminator) is followed directly by the
    // template of the next index, its continuation; the charge sequences come after all templates.
    let len0 = templates::len(&decode(&c, &k, 0).unwrap(), true) as u64;
    assert_eq!(m.entry_l[10], m.entry_l[0] + 4 * len0);
    assert!(m.entry_c[0] > m.entry_l[10] && m.entry_c[10] > m.entry_c[0]);
}

#[test]
fn fallthrough_resolves_to_next_charging_entry() {
    // `fallthrough` then `trap`: the target of index 0 is index 1's charging entry (index 1
    // follows a terminator, so it is a block start).
    let prog_blob = blob(&[1, 0], &[true, true]);
    let pb = parse(&prog_blob).unwrap();
    let prog = pb.as_program();
    let lay = layout(prog, true);
    let ins = Instr::NoArgs(NoArgsOp::Fallthrough);
    assert!(matches!(resolve(prog, 0, &ins), Some((Status::Cont, 1))));
    assert_eq!(static_target(prog, &lay, 0, &ins, 0), lay.entry_c[1]);
}
