use crate::place::{place, Bases};
use jam_recomp_arm64::compile::compile;

/// Concrete bases above 2^40, each region apart, exit outside the code.
fn bases() -> Bases {
    Bases {
        mem: 1 << 40,
        perm: (1 << 40) + (1 << 33),
        ctx: (1 << 40) + (1 << 34),
        djump: (1 << 40) + (1 << 35),
        code: (1 << 40) + (1 << 36),
        exit: 1 << 39,
    }
}

#[test]
fn place_accepts_and_relocates() {
    let m = compile(&[0, 0, 1, 0, 1]); // one `trap`
    let p = place(&m, bases()).expect("accepted");
    assert_eq!(p.call, bases().code + m.stubs.call);
    assert_eq!(p.panic, bases().code + m.stubs.panic);
    assert_eq!(p.entry_l.len(), m.entry_l.len());
    let mut k = 0;
    while k < m.entry_c.len() {
        assert_eq!(p.entry_c[k], bases().code + m.entry_c[k]);
        k += 1;
    }
}

/// Each check rejects on its own.
#[test]
fn place_rejects() {
    let m = compile(&[0, 0, 1, 0, 1]);
    let mut b = bases();
    b.exit = b.code; // exit inside the code
    assert!(place(&m, b).is_none());
    let mut b = bases();
    b.perm = b.mem + 5; // page table inside the region
    assert!(place(&m, b).is_none());
    let mut b = bases();
    b.mem = u64::MAX - 10; // region wraps
    assert!(place(&m, b).is_none());
    let mut b = bases();
    b.ctx = b.code + 1; // context block inside the code
    assert!(place(&m, b).is_none());
}

/// The native memory through the `Mem` trait: reads after writes, page modes.
#[test]
fn native_mem_ops() {
    use crate::native_mem::NativeMem;
    use jam_pvm::mem::{read_n, write_n, Mem};
    use jam_pvm::memory::Perm;
    let mut m = NativeMem::new();
    assert!(!m.readable(0x1000) && !m.writable(0x1000));
    m.set_page(0x1234, Perm::Read);
    assert!(m.readable(0x1000) && !m.writable(0x1fff) && !m.readable(0x2000));
    m.set_page(0x1234, Perm::Write);
    assert!(m.writable(0x1000));
    m.set_page(0x1234, Perm::None);
    assert!(!m.readable(0x1000));
    write_n(&mut m, 0xFFFF_FFFE, &[7, 8, 9]);
    let mut out = Vec::new();
    read_n(&m, 0xFFFF_FFFE, 3, &mut out);
    assert_eq!(out, vec![7, 8, 9]);
    assert_eq!(m.read(0), 9);
}
