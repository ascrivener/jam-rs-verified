//! The ARM64 instructions the recompiler emits, and their encoding as 32-bit words (Arm ARM,
//! chapter C4, "A64 instruction set encoding").
//!
//! `Inst` is the shared interface of every template: a template is a list of `Inst`, and
//! `encode` is the only way code bytes are produced. Each variant names one mnemonic family, and
//! each of its fields is exactly one field of the instruction word (and of LNSym's decoded
//! instruction). The proofs:
//! - `Refines.JamRecompArm64.Encode.encode_spec`: for every well-formed `x` (every `ImmN` field below
//!   2^N), `encode x` is the spec word `encWord x`.
//! - `lean-isa`, `decode_encWord`: LNSym's `decode_raw_inst (encWord x) = some (lnsymOf x)`, with
//!   `lnsymOf` a constructor-by-constructor bridge, proved injective on well-formed instructions.
//!
//! Immediates are held as their raw instruction fields (`Imm26` is the two's-complement word
//! offset, `Adr` keeps `immlo` and `immhi` apart) so that the bridge computes nothing. The checked
//! constructors (`ImmN::new`, the `*_offset` helpers) establish the field bounds.

/// A general-purpose register number. `R31` is XZR or SP, depending on the instruction and the
/// operand (as in the Arm ARM).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Gpr {
    X0,
    X1,
    X2,
    X3,
    X4,
    X5,
    X6,
    X7,
    X8,
    X9,
    X10,
    X11,
    X12,
    X13,
    X14,
    X15,
    X16,
    X17,
    X18,
    X19,
    X20,
    X21,
    X22,
    X23,
    X24,
    X25,
    X26,
    X27,
    X28,
    X29,
    X30,
    R31,
}

/// Operand size: `W` (32-bit, sf = 0) or `X` (64-bit, sf = 1).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Sf {
    W,
    X,
}

/// The shift of an add/subtract (shifted register) operand. (ROR is reserved there.)
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum AddShift {
    Lsl,
    Lsr,
    Asr,
}

/// The shift of a logical (shifted register) operand.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Shift {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

/// Logical operation (field `opc`). With `invert`, `And`/`Orr`/`Eor`/`Ands` are BIC/ORN/EON/BICS.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum LogicOp {
    And,
    Orr,
    Eor,
    Ands,
}

/// Variable shifts (data-processing, two source).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum ShiftVOp {
    Lslv,
    Lsrv,
    Asrv,
    Rorv,
}

/// Conditional select family (fields `op`, `op2`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum CselOp {
    Csel,
    Csinc,
    Csinv,
    Csneg,
}

/// Move wide (field `opc`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum MovOp {
    Movn,
    Movz,
    Movk,
}

/// Move-wide half-word position (field `hw`): the immediate is shifted left by 16 × hw.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Hw {
    H0,
    H1,
    H2,
    H3,
}

/// Bitfield move (field `opc`): signed or unsigned.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum BfOp {
    Sbfm,
    Ubfm,
}

/// Byte reversal (low two bits of `opcode`): REV16, REV32 (REV for `Sf::W`), REV64 (REV for `Sf::X`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum RevOpc {
    Rev16,
    Rev32,
    Rev64,
}

/// Access size of a load or store (field `size`): 1, 2, 4 or 8 bytes.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Size {
    B,
    H,
    W,
    X,
}

/// Load/store kind (field `opc`): `Str` (00), `Ldr` (01, zero-extending), `Ldrs` (10, sign-extending
/// to 64 bits: LDRSB/LDRSH/LDRSW Xt).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum LdStOp {
    Str,
    Ldr,
    Ldrs,
}

/// Index extension of a register-offset load or store (field `option`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Extend {
    Uxtw,
    Lsl,
    Sxtw,
    Sxtx,
}

/// Condition codes (Arm ARM C1.2.4).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Cond {
    Eq,
    Ne,
    Hs,
    Lo,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
    Nv,
}

/// Branch to register (field `opc`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum BrOp {
    Br,
    Ret,
}

/// A 2-bit immediate field. Invariant: the value is below 2^2.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub struct Imm2(u8);
/// A 6-bit immediate field. Invariant: the value is below 2^6.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub struct Imm6(u8);
/// A 12-bit immediate field. Invariant: the value is below 2^12.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub struct Imm12(u16);
/// A 19-bit immediate field. Invariant: the value is below 2^19.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub struct Imm19(u32);
/// A 26-bit immediate field. Invariant: the value is below 2^26.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub struct Imm26(u32);

impl Imm2 {
    /// The field 0.
    pub const ZERO: Imm2 = Imm2(0);

    /// A literal field: `v` must be below 2^2. Checked at compile time in a `const` context,
    /// and otherwise a panic (which the proofs show cannot happen for in-range literals).
    pub const fn lit(v: u8) -> Imm2 {
        assert!(v < 4);
        Imm2(v)
    }

    /// `Some` exactly when `v < 2^2`.
    pub fn new(v: u32) -> Option<Imm2> {
        if v < 4 {
            Some(Imm2(v as u8))
        } else {
            None
        }
    }
    pub fn get(self) -> u32 {
        self.0 as u32
    }
}

impl Imm6 {
    /// The field 0.
    pub const ZERO: Imm6 = Imm6(0);

    /// A literal field: `v` must be below 2^6. Checked at compile time in a `const` context,
    /// and otherwise a panic (which the proofs show cannot happen for in-range literals).
    pub const fn lit(v: u8) -> Imm6 {
        assert!(v < 64);
        Imm6(v)
    }

    /// `Some` exactly when `v < 2^6`.
    pub fn new(v: u32) -> Option<Imm6> {
        if v < 64 {
            Some(Imm6(v as u8))
        } else {
            None
        }
    }
    pub fn get(self) -> u32 {
        self.0 as u32
    }
}

impl Imm12 {
    /// The field 0.
    pub const ZERO: Imm12 = Imm12(0);

    /// A literal field: `v` must be below 2^12. Checked at compile time in a `const` context,
    /// and otherwise a panic (which the proofs show cannot happen for in-range literals).
    pub const fn lit(v: u16) -> Imm12 {
        assert!(v < 4096);
        Imm12(v)
    }

    /// `Some` exactly when `v < 2^12`.
    pub fn new(v: u32) -> Option<Imm12> {
        if v < 4096 {
            Some(Imm12(v as u16))
        } else {
            None
        }
    }
    pub fn get(self) -> u32 {
        self.0 as u32
    }
}

impl Imm19 {
    /// The field 0.
    pub const ZERO: Imm19 = Imm19(0);

    /// A literal field: `v` must be below 2^19. Checked at compile time in a `const` context,
    /// and otherwise a panic (which the proofs show cannot happen for in-range literals).
    pub const fn lit(v: u32) -> Imm19 {
        assert!(v < 524288);
        Imm19(v)
    }

    /// `Some` exactly when `v < 2^19`.
    pub fn new(v: u32) -> Option<Imm19> {
        if v < 0x8_0000 {
            Some(Imm19(v))
        } else {
            None
        }
    }
    pub fn get(self) -> u32 {
        self.0
    }
}

impl Imm26 {
    /// The field 0.
    pub const ZERO: Imm26 = Imm26(0);

    /// A literal field: `v` must be below 2^26. Checked at compile time in a `const` context,
    /// and otherwise a panic (which the proofs show cannot happen for in-range literals).
    pub const fn lit(v: u32) -> Imm26 {
        assert!(v < 67108864);
        Imm26(v)
    }

    /// `Some` exactly when `v < 2^26`.
    pub fn new(v: u32) -> Option<Imm26> {
        if v < 0x400_0000 {
            Some(Imm26(v))
        } else {
            None
        }
    }
    pub fn get(self) -> u32 {
        self.0
    }
}

/// The emitted instruction subset. Field names follow the Arm ARM; `rd`/`rt` is the destination or
/// transfer register, `rn`/`rm`/`ra` the sources.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(PartialEq, Eq, Debug))]
pub enum Inst {
    /// ADD/ADDS/SUB/SUBS (immediate): `rd := rn ± (imm12 << (lsl12 ? 12 : 0))`. CMP/CMN are
    /// SUBS/ADDS with `rd = R31`.
    AddSubImm {
        sf: Sf,
        sub: bool,
        setflags: bool,
        lsl12: bool,
        imm12: Imm12,
        rn: Gpr,
        rd: Gpr,
    },
    /// ADD/ADDS/SUB/SUBS (shifted register): `rd := rn ± shift(rm, imm6)`.
    AddSubReg {
        sf: Sf,
        sub: bool,
        setflags: bool,
        shift: AddShift,
        rm: Gpr,
        imm6: Imm6,
        rn: Gpr,
        rd: Gpr,
    },
    /// AND/ORR/EOR/ANDS (shifted register); with `invert`, BIC/ORN/EON/BICS.
    LogicalReg {
        sf: Sf,
        op: LogicOp,
        invert: bool,
        shift: Shift,
        rm: Gpr,
        imm6: Imm6,
        rn: Gpr,
        rd: Gpr,
    },
    /// AND/ORR/EOR/ANDS (bitmask immediate, fields N:immr:imms).
    LogicalImm {
        sf: Sf,
        op: LogicOp,
        n: bool,
        immr: Imm6,
        imms: Imm6,
        rn: Gpr,
        rd: Gpr,
    },
    /// LSLV/LSRV/ASRV/RORV.
    ShiftV {
        sf: Sf,
        op: ShiftVOp,
        rm: Gpr,
        rn: Gpr,
        rd: Gpr,
    },
    /// UDIV (`signed = false`) / SDIV.
    Div {
        sf: Sf,
        signed: bool,
        rm: Gpr,
        rn: Gpr,
        rd: Gpr,
    },
    /// MADD (`sub = false`) / MSUB: `rd := ra ± rn × rm`.
    MulAdd {
        sf: Sf,
        sub: bool,
        rm: Gpr,
        ra: Gpr,
        rn: Gpr,
        rd: Gpr,
    },
    /// UMULH (`signed = false`) / SMULH (64-bit only).
    MulHigh {
        signed: bool,
        rm: Gpr,
        rn: Gpr,
        rd: Gpr,
    },
    /// RBIT.
    Rbit { sf: Sf, rn: Gpr, rd: Gpr },
    /// CLZ.
    Clz { sf: Sf, rn: Gpr, rd: Gpr },
    /// REV16/REV32/REV (byte reversal).
    Rev {
        sf: Sf,
        opc: RevOpc,
        rn: Gpr,
        rd: Gpr,
    },
    /// CSEL/CSINC/CSINV/CSNEG: `rd := cond ? rn : f(rm)`.
    CondSel {
        sf: Sf,
        op: CselOp,
        rm: Gpr,
        cond: Cond,
        rn: Gpr,
        rd: Gpr,
    },
    /// MOVN/MOVZ/MOVK.
    MovWide {
        sf: Sf,
        op: MovOp,
        hw: Hw,
        imm16: u16,
        rd: Gpr,
    },
    /// SBFM/UBFM (LSL/LSR/ASR immediate, SXTB/SXTH/SXTW, UXTB/UXTH are aliases).
    Bitfield {
        sf: Sf,
        op: BfOp,
        n: bool,
        immr: Imm6,
        imms: Imm6,
        rn: Gpr,
        rd: Gpr,
    },
    /// EXTR (ROR immediate is EXTR with `rm = rn`): `rd := (rn : rm) >> imms`. `n` must equal `sf`.
    Extr {
        sf: Sf,
        n: bool,
        rm: Gpr,
        imms: Imm6,
        rn: Gpr,
        rd: Gpr,
    },
    /// LDR/STR (unsigned immediate offset, scaled by the access size).
    LdStImm {
        size: Size,
        op: LdStOp,
        imm12: Imm12,
        rn: Gpr,
        rt: Gpr,
    },
    /// LDR/STR (register offset): address `rn + ext(rm) << (scaled ? log2 size : 0)`.
    LdStReg {
        size: Size,
        op: LdStOp,
        rm: Gpr,
        ext: Extend,
        scaled: bool,
        rn: Gpr,
        rt: Gpr,
    },
    /// B (`link = false`) / BL: `pc := pc + signExtend(imm26 : 00)`.
    B { link: bool, imm26: Imm26 },
    /// B.cond: `pc := pc + signExtend(imm19 : 00)` when `cond` holds.
    BCond { cond: Cond, imm19: Imm19 },
    /// CBZ (`nonzero = false`) / CBNZ.
    Cbz {
        sf: Sf,
        nonzero: bool,
        imm19: Imm19,
        rt: Gpr,
    },
    /// BR/RET.
    BrReg { op: BrOp, rn: Gpr },
    /// NOP (HINT #0), for padding fixed-size templates.
    Nop,
    /// ADR (`page = false`) / ADRP: `rd := base + signExtend(immhi : immlo)` (× 4096 for ADRP).
    Adr {
        page: bool,
        immlo: Imm2,
        immhi: Imm19,
        rd: Gpr,
    },
}

pub fn reg_bits(r: Gpr) -> u32 {
    match r {
        Gpr::X0 => 0,
        Gpr::X1 => 1,
        Gpr::X2 => 2,
        Gpr::X3 => 3,
        Gpr::X4 => 4,
        Gpr::X5 => 5,
        Gpr::X6 => 6,
        Gpr::X7 => 7,
        Gpr::X8 => 8,
        Gpr::X9 => 9,
        Gpr::X10 => 10,
        Gpr::X11 => 11,
        Gpr::X12 => 12,
        Gpr::X13 => 13,
        Gpr::X14 => 14,
        Gpr::X15 => 15,
        Gpr::X16 => 16,
        Gpr::X17 => 17,
        Gpr::X18 => 18,
        Gpr::X19 => 19,
        Gpr::X20 => 20,
        Gpr::X21 => 21,
        Gpr::X22 => 22,
        Gpr::X23 => 23,
        Gpr::X24 => 24,
        Gpr::X25 => 25,
        Gpr::X26 => 26,
        Gpr::X27 => 27,
        Gpr::X28 => 28,
        Gpr::X29 => 29,
        Gpr::X30 => 30,
        Gpr::R31 => 31,
    }
}

pub fn bit(b: bool) -> u32 {
    if b {
        1
    } else {
        0
    }
}

pub fn sf_bits(sf: Sf) -> u32 {
    match sf {
        Sf::W => 0,
        Sf::X => 1,
    }
}

pub fn add_shift_bits(s: AddShift) -> u32 {
    match s {
        AddShift::Lsl => 0,
        AddShift::Lsr => 1,
        AddShift::Asr => 2,
    }
}

pub fn shift_bits(s: Shift) -> u32 {
    match s {
        Shift::Lsl => 0,
        Shift::Lsr => 1,
        Shift::Asr => 2,
        Shift::Ror => 3,
    }
}

pub fn logic_bits(op: LogicOp) -> u32 {
    match op {
        LogicOp::And => 0,
        LogicOp::Orr => 1,
        LogicOp::Eor => 2,
        LogicOp::Ands => 3,
    }
}

/// The `opcode` field of LSLV/LSRV/ASRV/RORV: 0b0010xx.
pub fn shiftv_bits(op: ShiftVOp) -> u32 {
    match op {
        ShiftVOp::Lslv => 0b001000,
        ShiftVOp::Lsrv => 0b001001,
        ShiftVOp::Asrv => 0b001010,
        ShiftVOp::Rorv => 0b001011,
    }
}

/// The `op` field of the conditional select family.
pub fn csel_op_bit(op: CselOp) -> u32 {
    match op {
        CselOp::Csel => 0,
        CselOp::Csinc => 0,
        CselOp::Csinv => 1,
        CselOp::Csneg => 1,
    }
}

/// The `op2` field of the conditional select family.
pub fn csel_op2_bits(op: CselOp) -> u32 {
    match op {
        CselOp::Csel => 0,
        CselOp::Csinc => 1,
        CselOp::Csinv => 0,
        CselOp::Csneg => 1,
    }
}

pub fn mov_bits(op: MovOp) -> u32 {
    match op {
        MovOp::Movn => 0b00,
        MovOp::Movz => 0b10,
        MovOp::Movk => 0b11,
    }
}

pub fn hw_bits(hw: Hw) -> u32 {
    match hw {
        Hw::H0 => 0,
        Hw::H1 => 1,
        Hw::H2 => 2,
        Hw::H3 => 3,
    }
}

pub fn bf_bits(op: BfOp) -> u32 {
    match op {
        BfOp::Sbfm => 0b00,
        BfOp::Ubfm => 0b10,
    }
}

/// The `opcode` field of REV16/REV32/REV64: 0b0000xx.
pub fn rev_bits(opc: RevOpc) -> u32 {
    match opc {
        RevOpc::Rev16 => 0b000001,
        RevOpc::Rev32 => 0b000010,
        RevOpc::Rev64 => 0b000011,
    }
}

pub fn size_bits(s: Size) -> u32 {
    match s {
        Size::B => 0,
        Size::H => 1,
        Size::W => 2,
        Size::X => 3,
    }
}

pub fn ldst_bits(op: LdStOp) -> u32 {
    match op {
        LdStOp::Str => 0b00,
        LdStOp::Ldr => 0b01,
        LdStOp::Ldrs => 0b10,
    }
}

pub fn extend_bits(e: Extend) -> u32 {
    match e {
        Extend::Uxtw => 0b010,
        Extend::Lsl => 0b011,
        Extend::Sxtw => 0b110,
        Extend::Sxtx => 0b111,
    }
}

pub fn cond_bits(c: Cond) -> u32 {
    match c {
        Cond::Eq => 0,
        Cond::Ne => 1,
        Cond::Hs => 2,
        Cond::Lo => 3,
        Cond::Mi => 4,
        Cond::Pl => 5,
        Cond::Vs => 6,
        Cond::Vc => 7,
        Cond::Hi => 8,
        Cond::Ls => 9,
        Cond::Ge => 10,
        Cond::Lt => 11,
        Cond::Gt => 12,
        Cond::Le => 13,
        Cond::Al => 14,
        Cond::Nv => 15,
    }
}

/// The `opcode` field of UDIV/SDIV: 0b00001o.
pub fn div_bits(signed: bool) -> u32 {
    if signed {
        0b000011
    } else {
        0b000010
    }
}

pub fn br_bits(op: BrOp) -> u32 {
    match op {
        BrOp::Br => 0b0000,
        BrOp::Ret => 0b0010,
    }
}

/// The 32-bit instruction word of `x`. Every field is placed at its bit position by a shift and
/// combined with `|`; for a well-formed `x` the fields do not overlap.
pub fn encode(x: &Inst) -> u32 {
    match *x {
        Inst::AddSubImm {
            sf,
            sub,
            setflags,
            lsl12,
            imm12,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (bit(sub) << 30)
                | (bit(setflags) << 29)
                | (0b100010 << 23)
                | (bit(lsl12) << 22)
                | (imm12.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::AddSubReg {
            sf,
            sub,
            setflags,
            shift,
            rm,
            imm6,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (bit(sub) << 30)
                | (bit(setflags) << 29)
                | (0b01011 << 24)
                | (add_shift_bits(shift) << 22)
                | (reg_bits(rm) << 16)
                | (imm6.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::LogicalReg {
            sf,
            op,
            invert,
            shift,
            rm,
            imm6,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (logic_bits(op) << 29)
                | (0b01010 << 24)
                | (shift_bits(shift) << 22)
                | (bit(invert) << 21)
                | (reg_bits(rm) << 16)
                | (imm6.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::LogicalImm {
            sf,
            op,
            n,
            immr,
            imms,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (logic_bits(op) << 29)
                | (0b100100 << 23)
                | (bit(n) << 22)
                | (immr.get() << 16)
                | (imms.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::ShiftV { sf, op, rm, rn, rd } => {
            (sf_bits(sf) << 31)
                | (0b11010110 << 21)
                | (reg_bits(rm) << 16)
                | (shiftv_bits(op) << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::Div {
            sf,
            signed,
            rm,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (0b11010110 << 21)
                | (reg_bits(rm) << 16)
                | (div_bits(signed) << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::MulAdd {
            sf,
            sub,
            rm,
            ra,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (0b11011 << 24)
                | (reg_bits(rm) << 16)
                | (bit(sub) << 15)
                | (reg_bits(ra) << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::MulHigh { signed, rm, rn, rd } => {
            (1 << 31)
                | (0b11011 << 24)
                | (bit(!signed) << 23)
                | (0b10 << 21)
                | (reg_bits(rm) << 16)
                | (0b11111 << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::Rbit { sf, rn, rd } => {
            (sf_bits(sf) << 31)
                | (1 << 30)
                | (0b11010110 << 21)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::Clz { sf, rn, rd } => {
            (sf_bits(sf) << 31)
                | (1 << 30)
                | (0b11010110 << 21)
                | (0b000100 << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::Rev { sf, opc, rn, rd } => {
            (sf_bits(sf) << 31)
                | (1 << 30)
                | (0b11010110 << 21)
                | (rev_bits(opc) << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::CondSel {
            sf,
            op,
            rm,
            cond,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (csel_op_bit(op) << 30)
                | (0b11010100 << 21)
                | (reg_bits(rm) << 16)
                | (cond_bits(cond) << 12)
                | (csel_op2_bits(op) << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::MovWide {
            sf,
            op,
            hw,
            imm16,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (mov_bits(op) << 29)
                | (0b100101 << 23)
                | (hw_bits(hw) << 21)
                | ((imm16 as u32) << 5)
                | reg_bits(rd)
        }
        Inst::Bitfield {
            sf,
            op,
            n,
            immr,
            imms,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (bf_bits(op) << 29)
                | (0b100110 << 23)
                | (bit(n) << 22)
                | (immr.get() << 16)
                | (imms.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::Extr {
            sf,
            n,
            rm,
            imms,
            rn,
            rd,
        } => {
            (sf_bits(sf) << 31)
                | (0b100111 << 23)
                | (bit(n) << 22)
                | (reg_bits(rm) << 16)
                | (imms.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rd)
        }
        Inst::LdStImm {
            size,
            op,
            imm12,
            rn,
            rt,
        } => {
            (size_bits(size) << 30)
                | (0b111 << 27)
                | (0b01 << 24)
                | (ldst_bits(op) << 22)
                | (imm12.get() << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rt)
        }
        Inst::LdStReg {
            size,
            op,
            rm,
            ext,
            scaled,
            rn,
            rt,
        } => {
            (size_bits(size) << 30)
                | (0b111 << 27)
                | (ldst_bits(op) << 22)
                | (1 << 21)
                | (reg_bits(rm) << 16)
                | (extend_bits(ext) << 13)
                | (bit(scaled) << 12)
                | (0b10 << 10)
                | (reg_bits(rn) << 5)
                | reg_bits(rt)
        }
        Inst::B { link, imm26 } => (bit(link) << 31) | (0b00101 << 26) | imm26.get(),
        Inst::BCond { cond, imm19 } => (0b01010100 << 24) | (imm19.get() << 5) | cond_bits(cond),
        Inst::Cbz {
            sf,
            nonzero,
            imm19,
            rt,
        } => {
            (sf_bits(sf) << 31)
                | (0b011010 << 25)
                | (bit(nonzero) << 24)
                | (imm19.get() << 5)
                | reg_bits(rt)
        }
        Inst::BrReg { op, rn } => {
            (0b1101011 << 25) | (br_bits(op) << 21) | (0b11111 << 16) | (reg_bits(rn) << 5)
        }
        Inst::Nop => (0b11010101000000110010 << 12) | (0b11111),
        Inst::Adr {
            page,
            immlo,
            immhi,
            rd,
        } => {
            (bit(page) << 31)
                | (immlo.get() << 29)
                | (0b10000 << 24)
                | (immhi.get() << 5)
                | reg_bits(rd)
        }
    }
}

/// The four code bytes of `x`, little-endian (the byte at the lowest address first).
pub fn encode_le(x: &Inst) -> [u8; 4] {
    let w = encode(x);
    [
        (w & 0xff) as u8,
        ((w >> 8) & 0xff) as u8,
        ((w >> 16) & 0xff) as u8,
        ((w >> 24) & 0xff) as u8,
    ]
}

/// The B/BL field for a branch from `from` to `to`: `Some` exactly when `to - from` (mod 2^64) is a
/// multiple of 4 in [-2^27, 2^27). Then `signExtend 64 (imm26 : 00) = to - from`.
pub fn imm26_offset(from: u64, to: u64) -> Option<Imm26> {
    let d = to.wrapping_sub(from);
    if d & 3 == 0 && d.wrapping_add(1 << 27) < (1 << 28) {
        Some(Imm26(((d >> 2) & 0x3ff_ffff) as u32))
    } else {
        None
    }
}

/// The B.cond/CBZ field for a branch from `from` to `to`: `Some` exactly when `to - from` (mod
/// 2^64) is a multiple of 4 in [-2^20, 2^20). Then `signExtend 64 (imm19 : 00) = to - from`.
pub fn imm19_offset(from: u64, to: u64) -> Option<Imm19> {
    let d = to.wrapping_sub(from);
    if d & 3 == 0 && d.wrapping_add(1 << 20) < (1 << 21) {
        Some(Imm19(((d >> 2) & 0x7_ffff) as u32))
    } else {
        None
    }
}

/// `B to`, placed at `from`, when in range (±128 MiB).
pub fn b_short(from: u64, to: u64) -> Option<Inst> {
    match imm26_offset(from, to) {
        Some(imm26) => Some(Inst::B { link: false, imm26 }),
        None => None,
    }
}

/// `B.cond to`, placed at `from`, when in range (±1 MiB).
pub fn bcond_short(cond: Cond, from: u64, to: u64) -> Option<Inst> {
    match imm19_offset(from, to) {
        Some(imm19) => Some(Inst::BCond { cond, imm19 }),
        None => None,
    }
}

/// `CBZ/CBNZ rt, to`, placed at `from`, when in range (±1 MiB).
pub fn cbz_short(sf: Sf, nonzero: bool, rt: Gpr, from: u64, to: u64) -> Option<Inst> {
    match imm19_offset(from, to) {
        Some(imm19) => Some(Inst::Cbz {
            sf,
            nonzero,
            imm19,
            rt,
        }),
        None => None,
    }
}

/// The far jump from `from` to `to`, any distance, position-independent, through X16 and X17:
/// `ADR X16, #0` ; `MOVZ X17, #d0` ; `MOVK X17, #d1, LSL #16` ; `MOVK X17, #d2, LSL #32` ;
/// `MOVK X17, #d3, LSL #48` ; `ADD X16, X16, X17` ; `BR X16`, with the ADR at `from` and
/// `d = to - from` (mod 2^64) in 16-bit pieces `d0`..`d3`. Always 7 instructions.
pub fn jump_far(from: u64, to: u64) -> [Inst; 7] {
    let d = to.wrapping_sub(from);
    [
        Inst::Adr {
            page: false,
            immlo: Imm2(0),
            immhi: Imm19(0),
            rd: Gpr::X16,
        },
        Inst::MovWide {
            sf: Sf::X,
            op: MovOp::Movz,
            hw: Hw::H0,
            imm16: (d & 0xffff) as u16,
            rd: Gpr::X17,
        },
        Inst::MovWide {
            sf: Sf::X,
            op: MovOp::Movk,
            hw: Hw::H1,
            imm16: ((d >> 16) & 0xffff) as u16,
            rd: Gpr::X17,
        },
        Inst::MovWide {
            sf: Sf::X,
            op: MovOp::Movk,
            hw: Hw::H2,
            imm16: ((d >> 32) & 0xffff) as u16,
            rd: Gpr::X17,
        },
        Inst::MovWide {
            sf: Sf::X,
            op: MovOp::Movk,
            hw: Hw::H3,
            imm16: ((d >> 48) & 0xffff) as u16,
            rd: Gpr::X17,
        },
        Inst::AddSubReg {
            sf: Sf::X,
            sub: false,
            setflags: false,
            shift: AddShift::Lsl,
            rm: Gpr::X17,
            imm6: Imm6(0),
            rn: Gpr::X16,
            rd: Gpr::X16,
        },
        Inst::BrReg {
            op: BrOp::Br,
            rn: Gpr::X16,
        },
    ]
}
