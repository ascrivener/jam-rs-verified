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
    let mut b = bases();
    b.code += 2; // code base not 4-byte aligned (everything else still fine)
    assert!(place(&m, b).is_none());
    let mut b = bases();
    // The region starts at context word 20: apart from words 0–19, but over the trampoline's
    // words 20–21, which the full 22-word context block covers.
    b.mem = b.ctx + 160;
    assert!(place(&m, b).is_none());
    let mut b = bases();
    b.mem = b.ctx + 176; // just past the 22-word block: accepted
    assert!(place(&m, b).is_some());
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

/// The loop with a stand-in for the native call: it reports ħ 7 at ı = 0 once, then ■ at ı = 9,
/// charging 5 gas each time. Checks the block is written, the handler runs over the native
/// memory, and the loop re-enters at next(ı).
#[test]
fn host_loop_dispatch() {
    use crate::host_loop::{psi_h_native, Call, Ctx};
    use crate::native_mem::NativeMem;
    use crate::place::Placed;
    use jam_pvm::exec::Status;
    use jam_pvm::psi_h::CountingHost;
    struct Fake {
        calls: u64,
        entries: Vec<u64>,
    }
    impl Call for Fake {
        fn call(&mut self, _mem: &mut NativeMem, ctx: &mut Ctx, _dj: &[u64], _call_addr: u64) {
            self.entries.push(ctx.w[18]);
            ctx.w[3] -= 5;
            if self.calls == 0 {
                ctx.w[0] = 5;
                ctx.w[1] = 7;
            } else {
                ctx.w[0] = 1;
                ctx.w[1] = 0;
                ctx.w[2] = 9;
            }
            self.calls += 1;
        }
    }
    // [ecalli 7; trap]: E(|j|) = 0, z = 0, E(|c|) = 3, c, k = 0b101.
    let blob = [0u8, 0, 3, 10, 7, 0, 0b101];
    let pl = Placed { entry_l: vec![100, 104, 108], entry_c: vec![200, 204, 208], djump: vec![], panic: 64, call: 0 };
    let mut c = Fake { calls: 0, entries: Vec::new() };
    let mut ctx = Ctx { w: [0; 22] };
    let mut mem = NativeMem::new();
    let mut regs = [0u64; 13];
    let mut host = CountingHost { calls: 0 };
    let (s, pc, g, _) = psi_h_native(&blob, &pl, &mut c, &mut ctx, &mut mem, 0, 100, false, &mut regs, &mut host);
    assert!(s == Status::Halt);
    assert_eq!((pc, g), (9, 80)); // 100 − 5 − 10 (handler) − 5
    // charging entry of 0, then (ϱ̃ = ⊥ kept, as the stand-in leaves word 4 at 0) the charging
    // entry of next(0) = 2
    assert_eq!(c.entries, vec![200, 208]);
    assert_eq!(regs[7], 7);
    assert_eq!(host.calls, 1);
}

/// `place_code` relocates from the code base alone, and each of its three checks rejects on its own.
#[test]
fn place_code_accepts_and_rejects() {
    use crate::place::place_code;
    let m = compile(&[0, 0, 1, 0, 1]);
    let b = bases();
    let p = place_code(&m, b.code, b.exit).expect("accepted");
    let q = place(&m, b).expect("accepted");
    assert_eq!((p.call, p.panic), (q.call, q.panic));
    assert!(p.entry_l == q.entry_l && p.entry_c == q.entry_c && p.djump == q.djump);
    assert!(place_code(&m, b.code, b.code).is_none()); // exit inside the code
    assert!(place_code(&m, u64::MAX - 3, 1 << 39).is_none()); // code wraps
    assert!(place_code(&m, b.code + 2, b.exit).is_none()); // code base not 4-byte aligned
}

/// Ψ_M on the native runtime with a stand-in runtime: `install` reports the code base and exit,
/// and the "native call" halts at once with φ_7 = 0x10000 (in the argument page, readable) and
/// φ_8 = 2, charging 3 gas. The result is the two argument octets, and 3 gas used.
#[test]
fn psi_m_native_halts() {
    use crate::host_loop::{Call, Ctx};
    use crate::native_mem::NativeMem;
    use crate::psi_m::{psi_m_native, Runtime};
    use jam_pvm::psi_h::CountingHost;
    use jam_pvm::psi_m::InvOutput;
    struct Fake {
        installed: usize,
    }
    impl Call for Fake {
        fn call(&mut self, _mem: &mut NativeMem, ctx: &mut Ctx, _dj: &[u64], _call_addr: u64) {
            ctx.w[0] = 1;
            ctx.w[1] = 0;
            ctx.w[3] -= 3;
            ctx.w[5 + 7] = 0xFEFF_0000;
            ctx.w[5 + 8] = 2;
        }
    }
    impl Runtime for Fake {
        fn install(&mut self, code: &[u8]) -> (u64, u64) {
            self.installed = code.len();
            (1 << 40, 1 << 39)
        }
    }
    // Y's blob: E(|m|) m E_3(|o|) E_3(|w|) E_2(z) E_3(s) o w E_4(|c|) c, with no metadata and
    // c = [trap].
    let c = [0u8, 0, 1, 0, 1];
    let mut b = vec![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    b.extend_from_slice(&(c.len() as u32).to_le_bytes());
    b.extend_from_slice(&c);
    let mut rt = Fake { installed: 0 };
    let mut host = CountingHost { calls: 0 };
    let (u, out) = psi_m_native(&mut rt, &b, 0, 100, &[5, 6], &mut host);
    assert!(rt.installed > 0);
    assert_eq!(u, 3);
    match out {
        InvOutput::Ok(v) => assert_eq!(v, vec![5, 6]),
        _ => panic!("expected ■ with output"),
    }
}

/// Regression: many host calls on a 2 MB stack. The stand-in machine reports the host call ħ 7 on
/// every call until the 200,000th, then halts; a recursive `host_loop::run` (one frame per host
/// call) overflowed this stack.
#[test]
fn host_loop_many_calls_on_small_stack() {
    use crate::host_loop::{psi_h_native, Call, Ctx};
    use crate::native_mem::NativeMem;
    use crate::place::Placed;
    use jam_pvm::exec::Status;
    use jam_pvm::psi_h::CountingHost;
    const N: u64 = 200_000;
    struct Fake {
        calls: u64,
    }
    impl Call for Fake {
        fn call(&mut self, _mem: &mut NativeMem, ctx: &mut Ctx, _dj: &[u64], _call_addr: u64) {
            ctx.w[3] -= 1;
            if self.calls < N {
                ctx.w[0] = 5;
                ctx.w[1] = 7;
            } else {
                ctx.w[0] = 1;
                ctx.w[1] = 0;
                ctx.w[2] = 0;
            }
            self.calls += 1;
        }
    }
    let (s, calls) = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // [ecalli 7; trap]: E(|j|) = 0, z = 0, E(|c|) = 3, c, k = 0b101.
            let blob = [0u8, 0, 3, 10, 7, 0, 0b101];
            let pl = Placed { entry_l: vec![100, 104, 108], entry_c: vec![200, 204, 208], djump: vec![], panic: 64, call: 0 };
            let mut c = Fake { calls: 0 };
            let mut ctx = Ctx { w: [0; 22] };
            let mut mem = NativeMem::new();
            let mut regs = [0u64; 13];
            let mut host = CountingHost { calls: 0 };
            let (s, _, _, _) =
                psi_h_native(&blob, &pl, &mut c, &mut ctx, &mut mem, 0, 1 << 40, false, &mut regs, &mut host);
            (s, host.calls)
        })
        .unwrap()
        .join()
        .expect("psi_h_native overflowed a 2 MB stack");
    assert!(s == Status::Halt);
    assert_eq!(calls, N);
}
