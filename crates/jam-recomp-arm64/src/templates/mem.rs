//! Memory templates (template group 2b): the ARM64 code for jam-lean's 30 memory rows
//! (`store_imm_*` §A.5.4, `load_*`/`store_*` §A.5.6, `store_imm_ind_*` §A.5.7,
//! `load_ind_*`/`store_ind_*` §A.5.10), and the shared memory slow path.
//!
//! Design (docs/recomp-mem.md): PVM memory is a flat 4 GiB region at X20 (`memBase`), with one
//! permission byte per page at X21 (`permBase`: 0 none, 1 read, 2 write). A template computes the
//! 32-bit address in X13, checks that the access stays in one page (and does not wrap 2^32),
//! checks the page's permission, then does one native `LDR`/`STR`. Every other case calls the
//! shared slow path, which checks octet by octet and reports jam-lean's exact fault or panic.
//!
//! Every function mirrors a Lean definition in lean-isa `RecompArm64/Templates/Mem.lean`
//! (`memCode`, built from `valCode`, `addrCode`, `checkCode`, `permCode`, `accessInst`,
//! `argCode`, `callCode`, `fixCode`) and `MemStub.lean` (`slowStub`). Their correctness against
//! jam-lean is `Recomp.Arm64.Mem.memTemplateOK` and `slowPathOK_holds`.
//!
//! Interface (templates/mod.rs): `len(ins, near)` instructions; `emit(ins, cx)` returns exactly
//! that many. The slow path is `slow_len()` instructions at `stubs.mem_slow`; the entry for an
//! access of `n` octets (`w` for a store) is at `mem_slow + 8 · slow_index(n, w)`.

use crate::encode::{
    imm19_offset, imm26_offset, AddShift, BrOp, Cond, Extend, Gpr, Hw, Imm12, Imm19, Imm2, Imm26,
    Imm6, Inst, LdStOp, LogicOp, MovOp, Sf, Shift, Size,
};
use crate::module::EmitCtx;
use jam_pvm::instr::{Instr, Reg, RegImmOp, RegTwoImmOp, TwoImmOp, TwoRegImmOp};

/// What an access does (Lean `Spec.Recomp.AccKind`).
#[derive(Clone, Copy)]
pub enum AccKind {
    /// Load into a register, sign-extended when `true`.
    Load(Reg, bool),
    /// Store a register's low octets.
    StoreReg(Reg),
    /// Store an immediate's low octets.
    StoreImm(u64),
}

/// One access (Lean `Spec.Recomp.Acc`): raw index `φ_base + off` (`off` alone without a base),
/// `n` octets.
#[derive(Clone, Copy)]
pub struct Acc {
    pub base: Option<Reg>,
    pub off: u64,
    pub n: usize,
    pub kind: AccKind,
}

/// Whether the access writes (Lean `Acc.w`).
pub fn acc_w(a: &Acc) -> bool {
    match a.kind {
        AccKind::Load(_, _) => false,
        _ => true,
    }
}

fn two_imm_width(op: TwoImmOp) -> usize {
    match op {
        TwoImmOp::StoreImmU8 => 1,
        TwoImmOp::StoreImmU16 => 2,
        TwoImmOp::StoreImmU32 => 4,
        TwoImmOp::StoreImmU64 => 8,
    }
}

fn reg_two_imm_width(op: RegTwoImmOp) -> usize {
    match op {
        RegTwoImmOp::StoreImmIndU8 => 1,
        RegTwoImmOp::StoreImmIndU16 => 2,
        RegTwoImmOp::StoreImmIndU32 => 4,
        RegTwoImmOp::StoreImmIndU64 => 8,
    }
}

fn mk(base: Option<Reg>, off: u64, n: usize, kind: AccKind) -> Option<Acc> {
    Some(Acc { base, off, n, kind })
}

/// The access of each memory row (Lean `Spec.Recomp.accOf`); `None` for every other row.
pub fn acc_of(ins: &Instr) -> Option<Acc> {
    match *ins {
        Instr::TwoImm(op, x, y) => mk(None, x, two_imm_width(op), AccKind::StoreImm(y)),
        Instr::RegImm(op, a, x) => match op {
            RegImmOp::LoadU8 => mk(None, x, 1, AccKind::Load(a, false)),
            RegImmOp::LoadI8 => mk(None, x, 1, AccKind::Load(a, true)),
            RegImmOp::LoadU16 => mk(None, x, 2, AccKind::Load(a, false)),
            RegImmOp::LoadI16 => mk(None, x, 2, AccKind::Load(a, true)),
            RegImmOp::LoadU32 => mk(None, x, 4, AccKind::Load(a, false)),
            RegImmOp::LoadI32 => mk(None, x, 4, AccKind::Load(a, true)),
            RegImmOp::LoadU64 => mk(None, x, 8, AccKind::Load(a, false)),
            RegImmOp::StoreU8 => mk(None, x, 1, AccKind::StoreReg(a)),
            RegImmOp::StoreU16 => mk(None, x, 2, AccKind::StoreReg(a)),
            RegImmOp::StoreU32 => mk(None, x, 4, AccKind::StoreReg(a)),
            RegImmOp::StoreU64 => mk(None, x, 8, AccKind::StoreReg(a)),
            _ => None,
        },
        Instr::RegTwoImm(op, a, x, y) => {
            mk(Some(a), x, reg_two_imm_width(op), AccKind::StoreImm(y))
        }
        Instr::TwoRegImm(op, a, b, x) => match op {
            TwoRegImmOp::StoreIndU8 => mk(Some(b), x, 1, AccKind::StoreReg(a)),
            TwoRegImmOp::StoreIndU16 => mk(Some(b), x, 2, AccKind::StoreReg(a)),
            TwoRegImmOp::StoreIndU32 => mk(Some(b), x, 4, AccKind::StoreReg(a)),
            TwoRegImmOp::StoreIndU64 => mk(Some(b), x, 8, AccKind::StoreReg(a)),
            TwoRegImmOp::LoadIndU8 => mk(Some(b), x, 1, AccKind::Load(a, false)),
            TwoRegImmOp::LoadIndI8 => mk(Some(b), x, 1, AccKind::Load(a, true)),
            TwoRegImmOp::LoadIndU16 => mk(Some(b), x, 2, AccKind::Load(a, false)),
            TwoRegImmOp::LoadIndI16 => mk(Some(b), x, 2, AccKind::Load(a, true)),
            TwoRegImmOp::LoadIndU32 => mk(Some(b), x, 4, AccKind::Load(a, false)),
            TwoRegImmOp::LoadIndI32 => mk(Some(b), x, 4, AccKind::Load(a, true)),
            TwoRegImmOp::LoadIndU64 => mk(Some(b), x, 8, AccKind::Load(a, false)),
            _ => None,
        },
        _ => None,
    }
}

/// φ_k lives in `Xk` (Lean `regMap`).
fn gpr(r: Reg) -> Gpr {
    match r {
        Reg::R0 => Gpr::X0,
        Reg::R1 => Gpr::X1,
        Reg::R2 => Gpr::X2,
        Reg::R3 => Gpr::X3,
        Reg::R4 => Gpr::X4,
        Reg::R5 => Gpr::X5,
        Reg::R6 => Gpr::X6,
        Reg::R7 => Gpr::X7,
        Reg::R8 => Gpr::X8,
        Reg::R9 => Gpr::X9,
        Reg::R10 => Gpr::X10,
        Reg::R11 => Gpr::X11,
        Reg::R12 => Gpr::X12,
    }
}

const ZR: Gpr = Gpr::R31;
const MEM_BASE: Gpr = Gpr::X20;
const PERM_BASE: Gpr = Gpr::X21;
const LINK: Gpr = Gpr::X30;

/// Bits `[16k, 16k + 16)` of `v` (Lean `chunk`).
fn chunk(v: u64, k: u32) -> u16 {
    ((v >> (16 * k)) & 0xffff) as u16
}

fn movw(op: MovOp, hw: Hw, imm16: u16, rd: Gpr) -> Inst {
    Inst::MovWide {
        sf: Sf::X,
        op,
        hw,
        imm16,
        rd,
    }
}

/// `ADD Wd, Wn, Wm` (`sf = W`, Lean `addRegW`) or `ADD Xd, Xn, Xm` (Lean `addReg`).
fn add_reg(sf: Sf, rd: Gpr, rn: Gpr, rm: Gpr) -> Inst {
    Inst::AddSubReg {
        sf,
        sub: false,
        setflags: false,
        shift: AddShift::Lsl,
        rm,
        imm6: Imm6::ZERO,
        rn,
        rd,
    }
}

/// ADD/SUB (immediate), no flags (Lean `addImm`, `addImmW`, `subImmW`).
fn add_imm(sf: Sf, sub: bool, rd: Gpr, rn: Gpr, imm12: Imm12) -> Inst {
    Inst::AddSubImm {
        sf,
        sub,
        setflags: false,
        lsl12: false,
        imm12,
        rn,
        rd,
    }
}

/// `CMP Xn, #imm12, LSL #(lsl12 ? 12 : 0)` (Lean `cmpImm`).
fn cmp_imm(rn: Gpr, imm12: Imm12, lsl12: bool) -> Inst {
    Inst::AddSubImm {
        sf: Sf::X,
        sub: true,
        setflags: true,
        lsl12,
        imm12,
        rn,
        rd: ZR,
    }
}

/// `ORR Xd, Xn, Xm, <shift> #k` (Lean `orrShift` with `Xn = XZR`, and `orrLsl`).
fn orr(rd: Gpr, rn: Gpr, rm: Gpr, shift: Shift, k: Imm6) -> Inst {
    Inst::LogicalReg {
        sf: Sf::X,
        op: LogicOp::Orr,
        invert: false,
        shift,
        rm,
        imm6: k,
        rn,
        rd,
    }
}

/// `Xd := Xm >>> k` (Lean `lsrImm`); `MOV Xd, Xm` for `k = 0`.
fn lsr_imm(rd: Gpr, rm: Gpr, k: Imm6) -> Inst {
    orr(rd, ZR, rm, Shift::Lsr, k)
}

/// `EOR Xd, Xn, Xm` (Lean `logReg 2 0`).
fn eor(rd: Gpr, rn: Gpr, rm: Gpr) -> Inst {
    Inst::LogicalReg {
        sf: Sf::X,
        op: LogicOp::Eor,
        invert: false,
        shift: Shift::Lsl,
        rm,
        imm6: Imm6::ZERO,
        rn,
        rd,
    }
}

/// Load or store `[Xn, Xm]` (Lean `ldstReg`).
fn ldst(size: Size, op: LdStOp, rt: Gpr, rn: Gpr, rm: Gpr) -> Inst {
    Inst::LdStReg {
        size,
        op,
        rm,
        ext: Extend::Lsl,
        scaled: false,
        rn,
        rt,
    }
}

/// `CBZ Wt` / `CBNZ Wt` (Lean `cbzW`, `cbnzW`).
fn cbz_w(nonzero: bool, rt: Gpr, imm19: Imm19) -> Inst {
    Inst::Cbz {
        sf: Sf::W,
        nonzero,
        imm19,
        rt,
    }
}

fn b(imm26: Imm26) -> Inst {
    Inst::B { link: false, imm26 }
}

/// The access-size field (Lean `sizeOf`).
fn size_of(n: usize) -> Size {
    match n {
        1 => Size::B,
        2 => Size::H,
        4 => Size::W,
        _ => Size::X,
    }
}

/// The slow-path entry index of (n, w) (Lean `slowIndex`).
pub fn slow_index(n: usize, w: bool) -> u64 {
    let j: u64 = match n {
        1 => 0,
        2 => 1,
        4 => 2,
        _ => 3,
    };
    if w {
        j + 4
    } else {
        j
    }
}

/* ---------- lengths ---------- */

fn val_len(a: &Acc) -> usize {
    match a.kind {
        AccKind::StoreImm(_) => 4,
        _ => 0,
    }
}

fn addr_len(a: &Acc) -> usize {
    match a.base {
        Some(_) => 3,
        None => 2,
    }
}

fn check_len(a: &Acc) -> usize {
    if a.n == 1 {
        0
    } else {
        4
    }
}

fn perm_len(a: &Acc) -> usize {
    if acc_w(a) {
        4
    } else {
        3
    }
}

fn arg_len(a: &Acc) -> usize {
    match a.kind {
        AccKind::StoreReg(_) => 1,
        _ => 0,
    }
}

fn call_len(near: bool) -> usize {
    if near {
        1
    } else {
        8
    }
}

fn fix_len(a: &Acc) -> usize {
    match a.kind {
        AccKind::Load(_, false) => 1,
        AccKind::Load(_, true) => 2,
        _ => 0,
    }
}

/// The fast part's length, up to and including `B end` (Lean `fastLen`).
fn fast_len(a: &Acc) -> usize {
    val_len(a) + addr_len(a) + check_len(a) + perm_len(a) + 2
}

/// The slow part's length (Lean `slowLen`).
fn slow_part_len(near: bool, a: &Acc) -> usize {
    2 + arg_len(a) + call_len(near) + fix_len(a)
}

/// Instruction count of the template for `ins` (Lean `(memCode near _ _ _ acc).length`). A row
/// that is not a memory row (never dispatched here) gets one `NOP`.
pub fn len(ins: &Instr, near: bool) -> usize {
    match acc_of(ins) {
        Some(a) => len_acc(&a, near),
        None => 1,
    }
}

/// Instruction count of the template for the access `a`.
pub fn len_acc(a: &Acc, near: bool) -> usize {
    fast_len(a) + slow_part_len(near, a)
}

/* ---------- the template ---------- */

/// The position-independent far jump from `from` to `to` through X16, X17 (Lean `farJump`; the
/// encoder's `jump_far`).
fn far_jump(v: &mut Vec<Inst>, from: u64, to: u64) {
    let d = to.wrapping_sub(from);
    v.push(Inst::Adr {
        page: false,
        immlo: Imm2::ZERO,
        immhi: Imm19::ZERO,
        rd: Gpr::X16,
    });
    v.push(movw(MovOp::Movz, Hw::H0, chunk(d, 0), Gpr::X17));
    v.push(movw(MovOp::Movk, Hw::H1, chunk(d, 1), Gpr::X17));
    v.push(movw(MovOp::Movk, Hw::H2, chunk(d, 2), Gpr::X17));
    v.push(movw(MovOp::Movk, Hw::H3, chunk(d, 3), Gpr::X17));
    v.push(add_reg(Sf::X, Gpr::X16, Gpr::X16, Gpr::X17));
    v.push(Inst::BrReg {
        op: BrOp::Br,
        rn: Gpr::X16,
    });
}

/// The call from `from` to `to` (Lean `callCode`): `BL` when near, else `ADR X30, #32` and the
/// far jump. A near call out of `BL` range (which the layout rules out) is emitted as a `NOP`.
fn call(v: &mut Vec<Inst>, near: bool, from: u64, to: u64) {
    if near {
        match imm26_offset(from, to) {
            Some(imm26) => v.push(Inst::B { link: true, imm26 }),
            None => v.push(Inst::Nop),
        }
    } else {
        v.push(Inst::Adr {
            page: false,
            immlo: Imm2::ZERO,
            immhi: Imm19::lit(8),
            rd: LINK,
        });
        far_jump(v, from.wrapping_add(4), to);
    }
}

/// The template for `ins` at `cx.at` (Lean `memCode cx.near _ cx.at cx.i acc`).
pub fn emit(ins: &Instr, cx: &EmitCtx) -> Vec<Inst> {
    match acc_of(ins) {
        Some(a) => emit_acc(&a, cx.near, cx.at, cx.i, cx.stubs.mem_slow),
        None => {
            let mut v = Vec::new();
            v.push(Inst::Nop);
            v
        }
    }
}

/// `valCode`: X15 := v for an immediate store.
fn val_code(v: &mut Vec<Inst>, a: &Acc) {
    if let AccKind::StoreImm(x) = a.kind {
        v.push(movw(MovOp::Movz, Hw::H0, chunk(x, 0), Gpr::X15));
        v.push(movw(MovOp::Movk, Hw::H1, chunk(x, 1), Gpr::X15));
        v.push(movw(MovOp::Movk, Hw::H2, chunk(x, 2), Gpr::X15));
        v.push(movw(MovOp::Movk, Hw::H3, chunk(x, 3), Gpr::X15));
    }
}

/// `addrCode`: X13 := (φ_base + off) mod 2^32.
fn addr_code(v: &mut Vec<Inst>, a: &Acc) {
    match a.base {
        Some(r) => {
            v.push(movw(MovOp::Movz, Hw::H0, chunk(a.off, 0), Gpr::X14));
            v.push(movw(MovOp::Movk, Hw::H1, chunk(a.off, 1), Gpr::X14));
            v.push(add_reg(Sf::W, Gpr::X13, gpr(r), Gpr::X14));
        }
        None => {
            v.push(movw(MovOp::Movz, Hw::H0, chunk(a.off, 0), Gpr::X13));
            v.push(movw(MovOp::Movk, Hw::H1, chunk(a.off, 1), Gpr::X13));
        }
    }
}

/// `checkCode a δ`: one page and no 2^32 wrap, else `B.HS` by `δ` words (to the slow label).
fn check_code(v: &mut Vec<Inst>, a: &Acc, delta: u32) {
    if a.n != 1 {
        v.push(add_imm(
            Sf::X,
            false,
            Gpr::X14,
            Gpr::X13,
            Imm12::lit((a.n - 1) as u16),
        ));
        v.push(eor(Gpr::X14, Gpr::X14, Gpr::X13));
        v.push(cmp_imm(Gpr::X14, Imm12::lit(1), true));
        v.push(Inst::BCond {
            cond: Cond::Hs,
            imm19: Imm19::lit(delta),
        });
    }
}

/// `permCode a δ`: X14 := perm[a >> 12]; to the slow label (`δ` words on) unless permitted.
fn perm_code(v: &mut Vec<Inst>, a: &Acc, delta: u32) {
    let dq = Imm19::lit(delta);
    v.push(lsr_imm(Gpr::X14, Gpr::X13, Imm6::lit(12)));
    v.push(ldst(Size::B, LdStOp::Ldr, Gpr::X14, PERM_BASE, Gpr::X14));
    if acc_w(a) {
        v.push(cmp_imm(Gpr::X14, Imm12::lit(2), false));
        v.push(Inst::BCond {
            cond: Cond::Ne,
            imm19: dq,
        });
    } else {
        v.push(cbz_w(false, Gpr::X14, dq));
    }
}

/// `accessInst` (the native access at B + a), then `B` by `skip` words (to the end).
fn access_code(v: &mut Vec<Inst>, a: &Acc, skip: u32) {
    let size = size_of(a.n);
    match a.kind {
        AccKind::Load(d, false) => v.push(ldst(size, LdStOp::Ldr, gpr(d), MEM_BASE, Gpr::X13)),
        AccKind::Load(d, true) => v.push(ldst(size, LdStOp::Ldrs, gpr(d), MEM_BASE, Gpr::X13)),
        AccKind::StoreReg(r) => v.push(ldst(size, LdStOp::Str, gpr(r), MEM_BASE, Gpr::X13)),
        AccKind::StoreImm(_) => v.push(ldst(size, LdStOp::Str, Gpr::X15, MEM_BASE, Gpr::X13)),
    }
    v.push(b(Imm26::lit(skip)));
}

/// The slow label: X14 := ı; then `argCode` (a register store's value into X15).
fn slow_head(v: &mut Vec<Inst>, a: &Acc, i: u32) {
    v.push(movw(MovOp::Movz, Hw::H0, chunk(i as u64, 0), Gpr::X14));
    v.push(movw(MovOp::Movk, Hw::H1, chunk(i as u64, 1), Gpr::X14));
    if let AccKind::StoreReg(r) = a.kind {
        v.push(lsr_imm(Gpr::X15, gpr(r), Imm6::ZERO));
    }
}

/// `fixCode`: the loaded value into φ_d, sign-extended for signed loads.
fn fix_code(v: &mut Vec<Inst>, a: &Acc) {
    match a.kind {
        AccKind::Load(d, false) => v.push(lsr_imm(gpr(d), Gpr::X15, Imm6::ZERO)),
        AccKind::Load(d, true) => {
            let k = Imm6::lit((64 - 8 * a.n) as u8);
            v.push(orr(gpr(d), ZR, Gpr::X15, Shift::Lsl, k));
            v.push(orr(gpr(d), ZR, gpr(d), Shift::Asr, k));
        }
        _ => {}
    }
}

/// The template for the access `a` at `at`, for index `i`, with the slow path at `mem_slow`
/// (Lean `memCode`).
pub fn emit_acc(a: &Acc, near: bool, at: u64, i: u32, mem_slow: u64) -> Vec<Inst> {
    let mut v = Vec::new();
    let p = val_len(a) + addr_len(a);
    let c = check_len(a);
    let q = perm_len(a);
    let f = fast_len(a);
    val_code(&mut v, a);
    addr_code(&mut v, a);
    check_code(&mut v, a, (f - (p + c - 1)) as u32);
    perm_code(&mut v, a, (f - (p + c + q - 1)) as u32);
    access_code(&mut v, a, (slow_part_len(near, a) + 1) as u32);
    slow_head(&mut v, a, i);
    // callCode, at callAt = at + 4 (f + 2 + |argCode|)
    let call_at = at.wrapping_add(4 * ((f + 2 + arg_len(a)) as u64));
    let entry = mem_slow.wrapping_add(8 * slow_index(a.n, acc_w(a)));
    call(&mut v, near, call_at, entry);
    fix_code(&mut v, a);
    v
}

/* ---------- the slow path ---------- */

/// Instruction count of the memory slow path (Lean `slowStub_length`).
pub fn slow_len() -> usize {
    59
}

/// Word-offset field for a branch from stub word `fr` to stub word `to` (Lean `off19`).
fn off19(fr: u32, to: u32) -> Imm19 {
    Imm19::lit(to.wrapping_sub(fr) & 0x7_ffff)
}

/// Word-offset field for a `B` from stub word `fr` to stub word `to` (Lean `off26`).
fn off26(fr: u32, to: u32) -> Imm26 {
    Imm26::lit(to.wrapping_sub(fr) & 0x3ff_ffff)
}

/// The permission check of the page of `src`, into X17 (Lean `chkCode`).
fn chk(v: &mut Vec<Inst>, w: bool, src: Gpr, off: Imm19) {
    let t = Gpr::X17;
    v.push(lsr_imm(t, src, Imm6::lit(12)));
    v.push(ldst(Size::B, LdStOp::Ldr, t, PERM_BASE, t));
    if w {
        v.push(cmp_imm(t, Imm12::lit(2), false));
        v.push(Inst::BCond {
            cond: Cond::Ne,
            imm19: off,
        });
    } else {
        v.push(cbz_w(false, t, off));
    }
}

/// The access width of slow-path entry `j` (Lean `stubEntry`).
fn entry_width(j: u32) -> u16 {
    let k = j % 4;
    if k == 0 {
        1
    } else if k == 1 {
        2
    } else if k == 2 {
        4
    } else {
        8
    }
}

/// The memory slow path (Lean `slowStub panicF exitF`), placed at `stubs.mem_slow`: 8 two-word
/// entries (`MOVZ X16, #n ; B common`), `common_r` (words 16–30), `common_w` (31–46) and the
/// exception tail (47–58), which leaves through the panic stub (☇) or the exit stub (F).
pub fn emit_slow(_near: bool) -> Vec<Inst> {
    let mut v = Vec::new();
    let x13 = Gpr::X13;
    let x14 = Gpr::X14;
    let x15 = Gpr::X15;
    let x16 = Gpr::X16;
    let x17 = Gpr::X17;
    let s = super::stub_offsets();
    // entries (words 0–15)
    let mut j: u32 = 0;
    while j < 8 {
        let n = entry_width(j);
        let target: u32 = if j < 4 { 16 } else { 31 };
        v.push(movw(MovOp::Movz, Hw::H0, n, x16));
        v.push(b(off26(2 * j + 1, target)));
        j += 1;
    }
    // common_r (words 16–30)
    chk(&mut v, false, x13, off19(18, 50));
    v.push(add_reg(Sf::W, x17, x13, x16));
    v.push(add_imm(Sf::W, true, x17, x17, Imm12::lit(1)));
    chk(&mut v, false, x17, off19(23, 47));
    v.push(movw(MovOp::Movz, Hw::H0, 0, x15));
    v.push(add_imm(Sf::W, true, x16, x16, Imm12::lit(1)));
    v.push(add_reg(Sf::W, x17, x13, x16));
    v.push(ldst(Size::B, LdStOp::Ldr, x17, MEM_BASE, x17));
    v.push(orr(x15, x17, x15, Shift::Lsl, Imm6::lit(8)));
    v.push(cbz_w(true, x16, off19(29, 25)));
    v.push(Inst::BrReg {
        op: BrOp::Ret,
        rn: LINK,
    });
    // common_w (words 31–46)
    chk(&mut v, true, x13, off19(34, 50));
    v.push(add_reg(Sf::W, x17, x13, x16));
    v.push(add_imm(Sf::W, true, x17, x17, Imm12::lit(1)));
    chk(&mut v, true, x17, off19(40, 47));
    v.push(ldst(Size::B, LdStOp::Str, x15, MEM_BASE, x13));
    v.push(add_imm(Sf::W, false, x13, x13, Imm12::lit(1)));
    v.push(lsr_imm(x15, x15, Imm6::lit(8)));
    v.push(add_imm(Sf::W, true, x16, x16, Imm12::lit(1)));
    v.push(cbz_w(true, x16, off19(45, 41)));
    v.push(Inst::BrReg {
        op: BrOp::Ret,
        rn: LINK,
    });
    // bad2 (words 47–49), bad1 (50), exc (51–58)
    v.push(add_reg(Sf::W, x17, x13, x16));
    v.push(add_imm(Sf::W, true, x17, x17, Imm12::lit(1)));
    v.push(b(off26(49, 51)));
    v.push(lsr_imm(x17, x13, Imm6::ZERO));
    v.push(lsr_imm(x17, x17, Imm6::lit(12)));
    v.push(orr(x17, ZR, x17, Shift::Lsl, Imm6::lit(12)));
    v.push(cmp_imm(x17, Imm12::lit(16), true));
    match imm19_offset(s.mem_slow.wrapping_add(4 * 54), s.panic) {
        Some(imm19) => v.push(Inst::BCond {
            cond: Cond::Lo,
            imm19,
        }),
        None => v.push(Inst::Nop),
    }
    v.push(movw(MovOp::Movz, Hw::H0, 4, x13));
    v.push(lsr_imm(x15, x14, Imm6::ZERO));
    v.push(lsr_imm(x14, x17, Imm6::ZERO));
    match imm26_offset(s.mem_slow.wrapping_add(4 * 58), s.exit) {
        Some(imm26) => v.push(b(imm26)),
        None => v.push(Inst::Nop),
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encode::encode;
    use crate::module::StubOffsets;
    use std::process::Command;

    /// One instance of each of the 30 memory rows.
    fn rows() -> Vec<Instr> {
        let (a, b) = (Reg::R3, Reg::R7);
        let (x, y) = (0xffff_ffff_8000_1234u64, 0x0123_4567_89ab_cdefu64);
        let mut v = Vec::new();
        for op in [
            TwoImmOp::StoreImmU8,
            TwoImmOp::StoreImmU16,
            TwoImmOp::StoreImmU32,
            TwoImmOp::StoreImmU64,
        ] {
            v.push(Instr::TwoImm(op, x, y));
        }
        for op in [
            RegImmOp::LoadU8,
            RegImmOp::LoadI8,
            RegImmOp::LoadU16,
            RegImmOp::LoadI16,
            RegImmOp::LoadU32,
            RegImmOp::LoadI32,
            RegImmOp::LoadU64,
            RegImmOp::StoreU8,
            RegImmOp::StoreU16,
            RegImmOp::StoreU32,
            RegImmOp::StoreU64,
        ] {
            v.push(Instr::RegImm(op, a, x));
        }
        for op in [
            RegTwoImmOp::StoreImmIndU8,
            RegTwoImmOp::StoreImmIndU16,
            RegTwoImmOp::StoreImmIndU32,
            RegTwoImmOp::StoreImmIndU64,
        ] {
            v.push(Instr::RegTwoImm(op, a, x, y));
        }
        for op in [
            TwoRegImmOp::StoreIndU8,
            TwoRegImmOp::StoreIndU16,
            TwoRegImmOp::StoreIndU32,
            TwoRegImmOp::StoreIndU64,
            TwoRegImmOp::LoadIndU8,
            TwoRegImmOp::LoadIndI8,
            TwoRegImmOp::LoadIndU16,
            TwoRegImmOp::LoadIndI16,
            TwoRegImmOp::LoadIndU32,
            TwoRegImmOp::LoadIndI32,
            TwoRegImmOp::LoadIndU64,
        ] {
            v.push(Instr::TwoRegImm(op, a, b, x));
        }
        v
    }

    fn cx(near: bool) -> EmitCtx {
        EmitCtx {
            at: 0x1000,
            cont: 0,
            target: 0,
            i: 0x0001_0002,
            term: false,
            near,
            djump_len: 0,
            stubs: StubOffsets {
                panic: 0x40,
                exit: 0x80,
                mem_slow: 0x100,
                call: 0,
            },
        }
    }

    #[test]
    fn rows_are_the_memory_rows() {
        let r = rows();
        assert_eq!(r.len(), 30);
        for ins in &r {
            assert!(jam_pvm::exec_mem::is_mem_instr(ins));
            assert!(acc_of(ins).is_some());
        }
    }

    #[test]
    fn len_matches_emit() {
        for ins in rows() {
            for near in [true, false] {
                assert_eq!(emit(&ins, &cx(near)).len(), len(&ins, near));
                assert!(len(&ins, true) <= len(&ins, false));
                assert!(len(&ins, near) >= 1);
            }
        }
        assert_eq!(emit_slow(true).len(), slow_len());
    }

    /// Disassemble `code` placed at offset 0 with LLVM (an independent decoder).
    fn disasm(code: &[Inst]) -> Vec<String> {
        let mut bytes = String::new();
        for x in code {
            for b in encode(x).to_le_bytes() {
                bytes.push_str(&format!("0x{:02x} ", b));
            }
        }
        let out = Command::new("llvm-mc")
            .args(["-triple=aarch64", "-disassemble"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut c| {
                use std::io::Write;
                c.stdin.take().unwrap().write_all(bytes.as_bytes())?;
                c.wait_with_output()
            })
            .expect("llvm-mc not found");
        String::from_utf8(out.stdout)
            .unwrap()
            .lines()
            .map(|l| {
                l.split("//")
                    .next()
                    .unwrap()
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .filter(|l| !l.is_empty() && !l.starts_with('.'))
            .collect()
    }

    #[test]
    fn llvm_mc_load_ind_i16_far() {
        // load_ind_i16 φ3 := 𝒳(μ[φ7 + x]), far call; at 0x1000, ı = 0x10002, slow entry 0x100 + 8
        let ins = Instr::TwoRegImm(
            TwoRegImmOp::LoadIndI16,
            Reg::R3,
            Reg::R7,
            0xffff_ffff_8000_1234,
        );
        let got = disasm(&emit(&ins, &cx(false)));
        // fast: 3 + 4 + 3 + 2 = 12; callAt = 0x1000 + 4·14 = 0x1038; far jump from 0x103c to 0x108
        let d: u64 = 0x108u64.wrapping_sub(0x103c);
        let want = vec![
            "mov x14, #4660".to_string(),
            "movk x14, #32768, lsl #16".into(),
            "add w13, w7, w14".into(),
            "add x14, x13, #1".into(),
            "eor x14, x14, x13".into(),
            "cmp x14, #1, lsl #12".into(),
            "b.hs #24".into(),
            "orr x14, xzr, x13, lsr #12".into(),
            "ldrb w14, [x21, x14]".into(),
            "cbz w14, #12".into(),
            "ldrsh x3, [x20, x13]".into(),
            format!("b #{}", 4 * (2 + 8 + 2 + 1)),
            "mov x14, #2".into(),
            "movk x14, #1, lsl #16".into(),
            "adr x30, #32".into(),
            "adr x16, #0".into(),
            format!("mov x17, #{}", d & 0xffff),
            format!("movk x17, #{}, lsl #16", (d >> 16) & 0xffff),
            format!("movk x17, #{}, lsl #32", (d >> 32) & 0xffff),
            format!("movk x17, #{}, lsl #48", (d >> 48) & 0xffff),
            "add x16, x16, x17".into(),
            "br x16".into(),
            "orr x3, xzr, x15, lsl #48".into(),
            "orr x3, xzr, x3, asr #48".into(),
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn llvm_mc_store_imm_ind_u32_near() {
        let ins = Instr::RegTwoImm(
            RegTwoImmOp::StoreImmIndU32,
            Reg::R3,
            8,
            0x0123_4567_89ab_cdef,
        );
        let got = disasm(&emit(&ins, &cx(true)));
        // fast: 4 + 3 + 4 + 4 + 2 = 17; callAt = 0x1000 + 4·19 = 0x104c; entry 0x100 + 8·6 = 0x130
        let want = vec![
            "mov x15, #52719".to_string(),
            "movk x15, #35243, lsl #16".into(),
            "movk x15, #17767, lsl #32".into(),
            "movk x15, #291, lsl #48".into(),
            "mov x14, #8".into(),
            "movk x14, #0, lsl #16".into(),
            "add w13, w3, w14".into(),
            "add x14, x13, #3".into(),
            "eor x14, x14, x13".into(),
            "cmp x14, #1, lsl #12".into(),
            "b.hs #28".into(),
            "orr x14, xzr, x13, lsr #12".into(),
            "ldrb w14, [x21, x14]".into(),
            "cmp x14, #2".into(),
            "b.ne #12".into(),
            "str w15, [x20, x13]".into(),
            "b #16".into(),
            "mov x14, #2".into(),
            "movk x14, #1, lsl #16".into(),
            format!("bl #{}", 0x130i64 - 0x104c),
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn llvm_mc_slow_path() {
        let got = disasm(&emit_slow(true));
        assert_eq!(got.len(), 59);
        assert_eq!(got[0], "mov x16, #1");
        assert_eq!(got[1], format!("b #{}", 4 * (16 - 1)));
        assert_eq!(got[14], "mov x16, #8");
        assert_eq!(got[15], format!("b #{}", 4 * (31 - 15)));
        assert_eq!(got[18], format!("cbz w17, #{}", 4 * (50 - 18)));
        assert_eq!(got[29], "cbnz w16, #-16");
        assert_eq!(got[30], "ret");
        assert_eq!(got[46], "ret");
        let s = crate::templates::stub_offsets();
        assert_eq!(
            got[54],
            format!("b.lo #{}", s.panic as i64 - (s.mem_slow as i64 + 4 * 54))
        );
        assert_eq!(
            got[58],
            format!("b #{}", s.exit as i64 - (s.mem_slow as i64 + 4 * 58))
        );
    }
}
