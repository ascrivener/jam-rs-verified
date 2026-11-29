//! Typed instructions and decoding (GP v0.8.1 §A.5), mirroring jam-lean's `PVM.Instr` and
//! `PVM.Program.decode`.
//!
//! The opcode enumerations and tables follow jam-lean's `PVM.Tables`, which is generated from the
//! paper's instruction tables.

// Explicit matches instead of `Option::map` with closures, which Aeneas translates less directly.
#![allow(clippy::manual_map)]

use crate::{imm_at, read_le, skip, zeta};

/// The argument formats of GP §A.5, one per subsubsection of the instruction tables.
///
/// Mirrors `PVM.ArgFormat`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ArgFormat {
    NoArgs,
    OneImm,
    RegExtImm,
    TwoImm,
    OneOffset,
    RegImm,
    RegTwoImm,
    RegImmOffset,
    TwoReg,
    TwoRegImm,
    TwoRegOffset,
    TwoRegTwoImm,
    ThreeReg,
}

/// The argument format of each opcode in $U$ (GP §A.5), or `None` for octets not in $U$.
///
/// Refines `PVM.formatOf?`.
pub fn format_of(op: u8) -> Option<ArgFormat> {
    match op {
        0 => Some(ArgFormat::NoArgs),
        1 => Some(ArgFormat::NoArgs),
        2 => Some(ArgFormat::NoArgs),
        10 => Some(ArgFormat::OneImm),
        20 => Some(ArgFormat::RegExtImm),
        30 => Some(ArgFormat::TwoImm),
        31 => Some(ArgFormat::TwoImm),
        32 => Some(ArgFormat::TwoImm),
        33 => Some(ArgFormat::TwoImm),
        40 => Some(ArgFormat::OneOffset),
        50 => Some(ArgFormat::RegImm),
        51 => Some(ArgFormat::RegImm),
        52 => Some(ArgFormat::RegImm),
        53 => Some(ArgFormat::RegImm),
        54 => Some(ArgFormat::RegImm),
        55 => Some(ArgFormat::RegImm),
        56 => Some(ArgFormat::RegImm),
        57 => Some(ArgFormat::RegImm),
        58 => Some(ArgFormat::RegImm),
        59 => Some(ArgFormat::RegImm),
        60 => Some(ArgFormat::RegImm),
        61 => Some(ArgFormat::RegImm),
        62 => Some(ArgFormat::RegImm),
        70 => Some(ArgFormat::RegTwoImm),
        71 => Some(ArgFormat::RegTwoImm),
        72 => Some(ArgFormat::RegTwoImm),
        73 => Some(ArgFormat::RegTwoImm),
        80 => Some(ArgFormat::RegImmOffset),
        81 => Some(ArgFormat::RegImmOffset),
        82 => Some(ArgFormat::RegImmOffset),
        83 => Some(ArgFormat::RegImmOffset),
        84 => Some(ArgFormat::RegImmOffset),
        85 => Some(ArgFormat::RegImmOffset),
        86 => Some(ArgFormat::RegImmOffset),
        87 => Some(ArgFormat::RegImmOffset),
        88 => Some(ArgFormat::RegImmOffset),
        89 => Some(ArgFormat::RegImmOffset),
        90 => Some(ArgFormat::RegImmOffset),
        100 => Some(ArgFormat::TwoReg),
        101 => Some(ArgFormat::TwoReg),
        102 => Some(ArgFormat::TwoReg),
        103 => Some(ArgFormat::TwoReg),
        104 => Some(ArgFormat::TwoReg),
        105 => Some(ArgFormat::TwoReg),
        106 => Some(ArgFormat::TwoReg),
        107 => Some(ArgFormat::TwoReg),
        108 => Some(ArgFormat::TwoReg),
        109 => Some(ArgFormat::TwoReg),
        110 => Some(ArgFormat::TwoReg),
        120 => Some(ArgFormat::TwoRegImm),
        121 => Some(ArgFormat::TwoRegImm),
        122 => Some(ArgFormat::TwoRegImm),
        123 => Some(ArgFormat::TwoRegImm),
        124 => Some(ArgFormat::TwoRegImm),
        125 => Some(ArgFormat::TwoRegImm),
        126 => Some(ArgFormat::TwoRegImm),
        127 => Some(ArgFormat::TwoRegImm),
        128 => Some(ArgFormat::TwoRegImm),
        129 => Some(ArgFormat::TwoRegImm),
        130 => Some(ArgFormat::TwoRegImm),
        131 => Some(ArgFormat::TwoRegImm),
        132 => Some(ArgFormat::TwoRegImm),
        133 => Some(ArgFormat::TwoRegImm),
        134 => Some(ArgFormat::TwoRegImm),
        135 => Some(ArgFormat::TwoRegImm),
        136 => Some(ArgFormat::TwoRegImm),
        137 => Some(ArgFormat::TwoRegImm),
        138 => Some(ArgFormat::TwoRegImm),
        139 => Some(ArgFormat::TwoRegImm),
        140 => Some(ArgFormat::TwoRegImm),
        141 => Some(ArgFormat::TwoRegImm),
        142 => Some(ArgFormat::TwoRegImm),
        143 => Some(ArgFormat::TwoRegImm),
        144 => Some(ArgFormat::TwoRegImm),
        145 => Some(ArgFormat::TwoRegImm),
        146 => Some(ArgFormat::TwoRegImm),
        147 => Some(ArgFormat::TwoRegImm),
        148 => Some(ArgFormat::TwoRegImm),
        149 => Some(ArgFormat::TwoRegImm),
        150 => Some(ArgFormat::TwoRegImm),
        151 => Some(ArgFormat::TwoRegImm),
        152 => Some(ArgFormat::TwoRegImm),
        153 => Some(ArgFormat::TwoRegImm),
        154 => Some(ArgFormat::TwoRegImm),
        155 => Some(ArgFormat::TwoRegImm),
        156 => Some(ArgFormat::TwoRegImm),
        157 => Some(ArgFormat::TwoRegImm),
        158 => Some(ArgFormat::TwoRegImm),
        159 => Some(ArgFormat::TwoRegImm),
        160 => Some(ArgFormat::TwoRegImm),
        161 => Some(ArgFormat::TwoRegImm),
        170 => Some(ArgFormat::TwoRegOffset),
        171 => Some(ArgFormat::TwoRegOffset),
        172 => Some(ArgFormat::TwoRegOffset),
        173 => Some(ArgFormat::TwoRegOffset),
        174 => Some(ArgFormat::TwoRegOffset),
        175 => Some(ArgFormat::TwoRegOffset),
        180 => Some(ArgFormat::TwoRegTwoImm),
        190 => Some(ArgFormat::ThreeReg),
        191 => Some(ArgFormat::ThreeReg),
        192 => Some(ArgFormat::ThreeReg),
        193 => Some(ArgFormat::ThreeReg),
        194 => Some(ArgFormat::ThreeReg),
        195 => Some(ArgFormat::ThreeReg),
        196 => Some(ArgFormat::ThreeReg),
        197 => Some(ArgFormat::ThreeReg),
        198 => Some(ArgFormat::ThreeReg),
        199 => Some(ArgFormat::ThreeReg),
        200 => Some(ArgFormat::ThreeReg),
        201 => Some(ArgFormat::ThreeReg),
        202 => Some(ArgFormat::ThreeReg),
        203 => Some(ArgFormat::ThreeReg),
        204 => Some(ArgFormat::ThreeReg),
        205 => Some(ArgFormat::ThreeReg),
        206 => Some(ArgFormat::ThreeReg),
        207 => Some(ArgFormat::ThreeReg),
        208 => Some(ArgFormat::ThreeReg),
        209 => Some(ArgFormat::ThreeReg),
        210 => Some(ArgFormat::ThreeReg),
        211 => Some(ArgFormat::ThreeReg),
        212 => Some(ArgFormat::ThreeReg),
        213 => Some(ArgFormat::ThreeReg),
        214 => Some(ArgFormat::ThreeReg),
        215 => Some(ArgFormat::ThreeReg),
        216 => Some(ArgFormat::ThreeReg),
        217 => Some(ArgFormat::ThreeReg),
        218 => Some(ArgFormat::ThreeReg),
        219 => Some(ArgFormat::ThreeReg),
        220 => Some(ArgFormat::ThreeReg),
        221 => Some(ArgFormat::ThreeReg),
        222 => Some(ArgFormat::ThreeReg),
        223 => Some(ArgFormat::ThreeReg),
        224 => Some(ArgFormat::ThreeReg),
        225 => Some(ArgFormat::ThreeReg),
        226 => Some(ArgFormat::ThreeReg),
        227 => Some(ArgFormat::ThreeReg),
        228 => Some(ArgFormat::ThreeReg),
        229 => Some(ArgFormat::ThreeReg),
        230 => Some(ArgFormat::ThreeReg),
        _ => None,
    }
}

/// Opcodes of GP §A.5.1. Mirrors `PVM.NoArgsOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NoArgsOp {
    /// Opcode 0.
    Trap = 0,
    /// Opcode 1.
    Fallthrough = 1,
    /// Opcode 2.
    Unlikely = 2,
}

/// The `NoArgsOp` with opcode `op`, if any.
///
/// Refines `PVM.NoArgsOp.ofOpcode?`.
pub fn no_args_op_of(op: u8) -> Option<NoArgsOp> {
    match op {
        0 => Some(NoArgsOp::Trap),
        1 => Some(NoArgsOp::Fallthrough),
        2 => Some(NoArgsOp::Unlikely),
        _ => None,
    }
}

/// Opcodes of GP §A.5.2. Mirrors `PVM.OneImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OneImmOp {
    /// Opcode 10.
    Ecalli = 10,
}

/// The `OneImmOp` with opcode `op`, if any.
///
/// Refines `PVM.OneImmOp.ofOpcode?`.
pub fn one_imm_op_of(op: u8) -> Option<OneImmOp> {
    match op {
        10 => Some(OneImmOp::Ecalli),
        _ => None,
    }
}

/// Opcodes of GP §A.5.3. Mirrors `PVM.RegExtImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RegExtImmOp {
    /// Opcode 20.
    LoadImm64 = 20,
}

/// The `RegExtImmOp` with opcode `op`, if any.
///
/// Refines `PVM.RegExtImmOp.ofOpcode?`.
pub fn reg_ext_imm_op_of(op: u8) -> Option<RegExtImmOp> {
    match op {
        20 => Some(RegExtImmOp::LoadImm64),
        _ => None,
    }
}

/// Opcodes of GP §A.5.4. Mirrors `PVM.TwoImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TwoImmOp {
    /// Opcode 30.
    StoreImmU8 = 30,
    /// Opcode 31.
    StoreImmU16 = 31,
    /// Opcode 32.
    StoreImmU32 = 32,
    /// Opcode 33.
    StoreImmU64 = 33,
}

/// The `TwoImmOp` with opcode `op`, if any.
///
/// Refines `PVM.TwoImmOp.ofOpcode?`.
pub fn two_imm_op_of(op: u8) -> Option<TwoImmOp> {
    match op {
        30 => Some(TwoImmOp::StoreImmU8),
        31 => Some(TwoImmOp::StoreImmU16),
        32 => Some(TwoImmOp::StoreImmU32),
        33 => Some(TwoImmOp::StoreImmU64),
        _ => None,
    }
}

/// Opcodes of GP §A.5.5. Mirrors `PVM.OneOffsetOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OneOffsetOp {
    /// Opcode 40.
    Jump = 40,
}

/// The `OneOffsetOp` with opcode `op`, if any.
///
/// Refines `PVM.OneOffsetOp.ofOpcode?`.
pub fn one_offset_op_of(op: u8) -> Option<OneOffsetOp> {
    match op {
        40 => Some(OneOffsetOp::Jump),
        _ => None,
    }
}

/// Opcodes of GP §A.5.6. Mirrors `PVM.RegImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RegImmOp {
    /// Opcode 50.
    JumpInd = 50,
    /// Opcode 51.
    LoadImm = 51,
    /// Opcode 52.
    LoadU8 = 52,
    /// Opcode 53.
    LoadI8 = 53,
    /// Opcode 54.
    LoadU16 = 54,
    /// Opcode 55.
    LoadI16 = 55,
    /// Opcode 56.
    LoadU32 = 56,
    /// Opcode 57.
    LoadI32 = 57,
    /// Opcode 58.
    LoadU64 = 58,
    /// Opcode 59.
    StoreU8 = 59,
    /// Opcode 60.
    StoreU16 = 60,
    /// Opcode 61.
    StoreU32 = 61,
    /// Opcode 62.
    StoreU64 = 62,
}

/// The `RegImmOp` with opcode `op`, if any.
///
/// Refines `PVM.RegImmOp.ofOpcode?`.
pub fn reg_imm_op_of(op: u8) -> Option<RegImmOp> {
    match op {
        50 => Some(RegImmOp::JumpInd),
        51 => Some(RegImmOp::LoadImm),
        52 => Some(RegImmOp::LoadU8),
        53 => Some(RegImmOp::LoadI8),
        54 => Some(RegImmOp::LoadU16),
        55 => Some(RegImmOp::LoadI16),
        56 => Some(RegImmOp::LoadU32),
        57 => Some(RegImmOp::LoadI32),
        58 => Some(RegImmOp::LoadU64),
        59 => Some(RegImmOp::StoreU8),
        60 => Some(RegImmOp::StoreU16),
        61 => Some(RegImmOp::StoreU32),
        62 => Some(RegImmOp::StoreU64),
        _ => None,
    }
}

/// Opcodes of GP §A.5.7. Mirrors `PVM.RegTwoImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RegTwoImmOp {
    /// Opcode 70.
    StoreImmIndU8 = 70,
    /// Opcode 71.
    StoreImmIndU16 = 71,
    /// Opcode 72.
    StoreImmIndU32 = 72,
    /// Opcode 73.
    StoreImmIndU64 = 73,
}

/// The `RegTwoImmOp` with opcode `op`, if any.
///
/// Refines `PVM.RegTwoImmOp.ofOpcode?`.
pub fn reg_two_imm_op_of(op: u8) -> Option<RegTwoImmOp> {
    match op {
        70 => Some(RegTwoImmOp::StoreImmIndU8),
        71 => Some(RegTwoImmOp::StoreImmIndU16),
        72 => Some(RegTwoImmOp::StoreImmIndU32),
        73 => Some(RegTwoImmOp::StoreImmIndU64),
        _ => None,
    }
}

/// Opcodes of GP §A.5.8. Mirrors `PVM.RegImmOffsetOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RegImmOffsetOp {
    /// Opcode 80.
    LoadImmJump = 80,
    /// Opcode 81.
    BranchEqImm = 81,
    /// Opcode 82.
    BranchNeImm = 82,
    /// Opcode 83.
    BranchLtUImm = 83,
    /// Opcode 84.
    BranchLeUImm = 84,
    /// Opcode 85.
    BranchGeUImm = 85,
    /// Opcode 86.
    BranchGtUImm = 86,
    /// Opcode 87.
    BranchLtSImm = 87,
    /// Opcode 88.
    BranchLeSImm = 88,
    /// Opcode 89.
    BranchGeSImm = 89,
    /// Opcode 90.
    BranchGtSImm = 90,
}

/// The `RegImmOffsetOp` with opcode `op`, if any.
///
/// Refines `PVM.RegImmOffsetOp.ofOpcode?`.
pub fn reg_imm_offset_op_of(op: u8) -> Option<RegImmOffsetOp> {
    match op {
        80 => Some(RegImmOffsetOp::LoadImmJump),
        81 => Some(RegImmOffsetOp::BranchEqImm),
        82 => Some(RegImmOffsetOp::BranchNeImm),
        83 => Some(RegImmOffsetOp::BranchLtUImm),
        84 => Some(RegImmOffsetOp::BranchLeUImm),
        85 => Some(RegImmOffsetOp::BranchGeUImm),
        86 => Some(RegImmOffsetOp::BranchGtUImm),
        87 => Some(RegImmOffsetOp::BranchLtSImm),
        88 => Some(RegImmOffsetOp::BranchLeSImm),
        89 => Some(RegImmOffsetOp::BranchGeSImm),
        90 => Some(RegImmOffsetOp::BranchGtSImm),
        _ => None,
    }
}

/// Opcodes of GP §A.5.9. Mirrors `PVM.TwoRegOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TwoRegOp {
    /// Opcode 100.
    MoveReg = 100,
    /// Opcode 101.
    CountSetBits64 = 101,
    /// Opcode 102.
    CountSetBits32 = 102,
    /// Opcode 103.
    LeadingZeroBits64 = 103,
    /// Opcode 104.
    LeadingZeroBits32 = 104,
    /// Opcode 105.
    TrailingZeroBits64 = 105,
    /// Opcode 106.
    TrailingZeroBits32 = 106,
    /// Opcode 107.
    SignExtend8 = 107,
    /// Opcode 108.
    SignExtend16 = 108,
    /// Opcode 109.
    ZeroExtend16 = 109,
    /// Opcode 110.
    ReverseBytes = 110,
}

/// The `TwoRegOp` with opcode `op`, if any.
///
/// Refines `PVM.TwoRegOp.ofOpcode?`.
pub fn two_reg_op_of(op: u8) -> Option<TwoRegOp> {
    match op {
        100 => Some(TwoRegOp::MoveReg),
        101 => Some(TwoRegOp::CountSetBits64),
        102 => Some(TwoRegOp::CountSetBits32),
        103 => Some(TwoRegOp::LeadingZeroBits64),
        104 => Some(TwoRegOp::LeadingZeroBits32),
        105 => Some(TwoRegOp::TrailingZeroBits64),
        106 => Some(TwoRegOp::TrailingZeroBits32),
        107 => Some(TwoRegOp::SignExtend8),
        108 => Some(TwoRegOp::SignExtend16),
        109 => Some(TwoRegOp::ZeroExtend16),
        110 => Some(TwoRegOp::ReverseBytes),
        _ => None,
    }
}

/// Opcodes of GP §A.5.10. Mirrors `PVM.TwoRegImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TwoRegImmOp {
    /// Opcode 120.
    StoreIndU8 = 120,
    /// Opcode 121.
    StoreIndU16 = 121,
    /// Opcode 122.
    StoreIndU32 = 122,
    /// Opcode 123.
    StoreIndU64 = 123,
    /// Opcode 124.
    LoadIndU8 = 124,
    /// Opcode 125.
    LoadIndI8 = 125,
    /// Opcode 126.
    LoadIndU16 = 126,
    /// Opcode 127.
    LoadIndI16 = 127,
    /// Opcode 128.
    LoadIndU32 = 128,
    /// Opcode 129.
    LoadIndI32 = 129,
    /// Opcode 130.
    LoadIndU64 = 130,
    /// Opcode 131.
    AddImm32 = 131,
    /// Opcode 132.
    AndImm = 132,
    /// Opcode 133.
    XorImm = 133,
    /// Opcode 134.
    OrImm = 134,
    /// Opcode 135.
    MulImm32 = 135,
    /// Opcode 136.
    SetLtUImm = 136,
    /// Opcode 137.
    SetLtSImm = 137,
    /// Opcode 138.
    ShloLImm32 = 138,
    /// Opcode 139.
    ShloRImm32 = 139,
    /// Opcode 140.
    SharRImm32 = 140,
    /// Opcode 141.
    NegAddImm32 = 141,
    /// Opcode 142.
    SetGtUImm = 142,
    /// Opcode 143.
    SetGtSImm = 143,
    /// Opcode 144.
    ShloLImmAlt32 = 144,
    /// Opcode 145.
    ShloRImmAlt32 = 145,
    /// Opcode 146.
    SharRImmAlt32 = 146,
    /// Opcode 147.
    CmovIzImm = 147,
    /// Opcode 148.
    CmovNzImm = 148,
    /// Opcode 149.
    AddImm64 = 149,
    /// Opcode 150.
    MulImm64 = 150,
    /// Opcode 151.
    ShloLImm64 = 151,
    /// Opcode 152.
    ShloRImm64 = 152,
    /// Opcode 153.
    SharRImm64 = 153,
    /// Opcode 154.
    NegAddImm64 = 154,
    /// Opcode 155.
    ShloLImmAlt64 = 155,
    /// Opcode 156.
    ShloRImmAlt64 = 156,
    /// Opcode 157.
    SharRImmAlt64 = 157,
    /// Opcode 158.
    RotR64Imm = 158,
    /// Opcode 159.
    RotR64ImmAlt = 159,
    /// Opcode 160.
    RotR32Imm = 160,
    /// Opcode 161.
    RotR32ImmAlt = 161,
}

/// The `TwoRegImmOp` with opcode `op`, if any.
///
/// Refines `PVM.TwoRegImmOp.ofOpcode?`.
pub fn two_reg_imm_op_of(op: u8) -> Option<TwoRegImmOp> {
    match op {
        120 => Some(TwoRegImmOp::StoreIndU8),
        121 => Some(TwoRegImmOp::StoreIndU16),
        122 => Some(TwoRegImmOp::StoreIndU32),
        123 => Some(TwoRegImmOp::StoreIndU64),
        124 => Some(TwoRegImmOp::LoadIndU8),
        125 => Some(TwoRegImmOp::LoadIndI8),
        126 => Some(TwoRegImmOp::LoadIndU16),
        127 => Some(TwoRegImmOp::LoadIndI16),
        128 => Some(TwoRegImmOp::LoadIndU32),
        129 => Some(TwoRegImmOp::LoadIndI32),
        130 => Some(TwoRegImmOp::LoadIndU64),
        131 => Some(TwoRegImmOp::AddImm32),
        132 => Some(TwoRegImmOp::AndImm),
        133 => Some(TwoRegImmOp::XorImm),
        134 => Some(TwoRegImmOp::OrImm),
        135 => Some(TwoRegImmOp::MulImm32),
        136 => Some(TwoRegImmOp::SetLtUImm),
        137 => Some(TwoRegImmOp::SetLtSImm),
        138 => Some(TwoRegImmOp::ShloLImm32),
        139 => Some(TwoRegImmOp::ShloRImm32),
        140 => Some(TwoRegImmOp::SharRImm32),
        141 => Some(TwoRegImmOp::NegAddImm32),
        142 => Some(TwoRegImmOp::SetGtUImm),
        143 => Some(TwoRegImmOp::SetGtSImm),
        144 => Some(TwoRegImmOp::ShloLImmAlt32),
        145 => Some(TwoRegImmOp::ShloRImmAlt32),
        146 => Some(TwoRegImmOp::SharRImmAlt32),
        147 => Some(TwoRegImmOp::CmovIzImm),
        148 => Some(TwoRegImmOp::CmovNzImm),
        149 => Some(TwoRegImmOp::AddImm64),
        150 => Some(TwoRegImmOp::MulImm64),
        151 => Some(TwoRegImmOp::ShloLImm64),
        152 => Some(TwoRegImmOp::ShloRImm64),
        153 => Some(TwoRegImmOp::SharRImm64),
        154 => Some(TwoRegImmOp::NegAddImm64),
        155 => Some(TwoRegImmOp::ShloLImmAlt64),
        156 => Some(TwoRegImmOp::ShloRImmAlt64),
        157 => Some(TwoRegImmOp::SharRImmAlt64),
        158 => Some(TwoRegImmOp::RotR64Imm),
        159 => Some(TwoRegImmOp::RotR64ImmAlt),
        160 => Some(TwoRegImmOp::RotR32Imm),
        161 => Some(TwoRegImmOp::RotR32ImmAlt),
        _ => None,
    }
}

/// Opcodes of GP §A.5.11. Mirrors `PVM.TwoRegOffsetOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TwoRegOffsetOp {
    /// Opcode 170.
    BranchEq = 170,
    /// Opcode 171.
    BranchNe = 171,
    /// Opcode 172.
    BranchLtU = 172,
    /// Opcode 173.
    BranchLtS = 173,
    /// Opcode 174.
    BranchGeU = 174,
    /// Opcode 175.
    BranchGeS = 175,
}

/// The `TwoRegOffsetOp` with opcode `op`, if any.
///
/// Refines `PVM.TwoRegOffsetOp.ofOpcode?`.
pub fn two_reg_offset_op_of(op: u8) -> Option<TwoRegOffsetOp> {
    match op {
        170 => Some(TwoRegOffsetOp::BranchEq),
        171 => Some(TwoRegOffsetOp::BranchNe),
        172 => Some(TwoRegOffsetOp::BranchLtU),
        173 => Some(TwoRegOffsetOp::BranchLtS),
        174 => Some(TwoRegOffsetOp::BranchGeU),
        175 => Some(TwoRegOffsetOp::BranchGeS),
        _ => None,
    }
}

/// Opcodes of GP §A.5.12. Mirrors `PVM.TwoRegTwoImmOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TwoRegTwoImmOp {
    /// Opcode 180.
    LoadImmJumpInd = 180,
}

/// The `TwoRegTwoImmOp` with opcode `op`, if any.
///
/// Refines `PVM.TwoRegTwoImmOp.ofOpcode?`.
pub fn two_reg_two_imm_op_of(op: u8) -> Option<TwoRegTwoImmOp> {
    match op {
        180 => Some(TwoRegTwoImmOp::LoadImmJumpInd),
        _ => None,
    }
}

/// Opcodes of GP §A.5.13. Mirrors `PVM.ThreeRegOp`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ThreeRegOp {
    /// Opcode 190.
    Add32 = 190,
    /// Opcode 191.
    Sub32 = 191,
    /// Opcode 192.
    Mul32 = 192,
    /// Opcode 193.
    DivU32 = 193,
    /// Opcode 194.
    DivS32 = 194,
    /// Opcode 195.
    RemU32 = 195,
    /// Opcode 196.
    RemS32 = 196,
    /// Opcode 197.
    ShloL32 = 197,
    /// Opcode 198.
    ShloR32 = 198,
    /// Opcode 199.
    SharR32 = 199,
    /// Opcode 200.
    Add64 = 200,
    /// Opcode 201.
    Sub64 = 201,
    /// Opcode 202.
    Mul64 = 202,
    /// Opcode 203.
    DivU64 = 203,
    /// Opcode 204.
    DivS64 = 204,
    /// Opcode 205.
    RemU64 = 205,
    /// Opcode 206.
    RemS64 = 206,
    /// Opcode 207.
    ShloL64 = 207,
    /// Opcode 208.
    ShloR64 = 208,
    /// Opcode 209.
    SharR64 = 209,
    /// Opcode 210.
    And = 210,
    /// Opcode 211.
    Xor = 211,
    /// Opcode 212.
    Or = 212,
    /// Opcode 213.
    MulUpperSS = 213,
    /// Opcode 214.
    MulUpperUU = 214,
    /// Opcode 215.
    MulUpperSU = 215,
    /// Opcode 216.
    SetLtU = 216,
    /// Opcode 217.
    SetLtS = 217,
    /// Opcode 218.
    CmovIz = 218,
    /// Opcode 219.
    CmovNz = 219,
    /// Opcode 220.
    RotL64 = 220,
    /// Opcode 221.
    RotL32 = 221,
    /// Opcode 222.
    RotR64 = 222,
    /// Opcode 223.
    RotR32 = 223,
    /// Opcode 224.
    AndInv = 224,
    /// Opcode 225.
    OrInv = 225,
    /// Opcode 226.
    Xnor = 226,
    /// Opcode 227.
    Max = 227,
    /// Opcode 228.
    MaxU = 228,
    /// Opcode 229.
    Min = 229,
    /// Opcode 230.
    MinU = 230,
}

/// The `ThreeRegOp` with opcode `op`, if any.
///
/// Refines `PVM.ThreeRegOp.ofOpcode?`.
pub fn three_reg_op_of(op: u8) -> Option<ThreeRegOp> {
    match op {
        190 => Some(ThreeRegOp::Add32),
        191 => Some(ThreeRegOp::Sub32),
        192 => Some(ThreeRegOp::Mul32),
        193 => Some(ThreeRegOp::DivU32),
        194 => Some(ThreeRegOp::DivS32),
        195 => Some(ThreeRegOp::RemU32),
        196 => Some(ThreeRegOp::RemS32),
        197 => Some(ThreeRegOp::ShloL32),
        198 => Some(ThreeRegOp::ShloR32),
        199 => Some(ThreeRegOp::SharR32),
        200 => Some(ThreeRegOp::Add64),
        201 => Some(ThreeRegOp::Sub64),
        202 => Some(ThreeRegOp::Mul64),
        203 => Some(ThreeRegOp::DivU64),
        204 => Some(ThreeRegOp::DivS64),
        205 => Some(ThreeRegOp::RemU64),
        206 => Some(ThreeRegOp::RemS64),
        207 => Some(ThreeRegOp::ShloL64),
        208 => Some(ThreeRegOp::ShloR64),
        209 => Some(ThreeRegOp::SharR64),
        210 => Some(ThreeRegOp::And),
        211 => Some(ThreeRegOp::Xor),
        212 => Some(ThreeRegOp::Or),
        213 => Some(ThreeRegOp::MulUpperSS),
        214 => Some(ThreeRegOp::MulUpperUU),
        215 => Some(ThreeRegOp::MulUpperSU),
        216 => Some(ThreeRegOp::SetLtU),
        217 => Some(ThreeRegOp::SetLtS),
        218 => Some(ThreeRegOp::CmovIz),
        219 => Some(ThreeRegOp::CmovNz),
        220 => Some(ThreeRegOp::RotL64),
        221 => Some(ThreeRegOp::RotL32),
        222 => Some(ThreeRegOp::RotR64),
        223 => Some(ThreeRegOp::RotR32),
        224 => Some(ThreeRegOp::AndInv),
        225 => Some(ThreeRegOp::OrInv),
        226 => Some(ThreeRegOp::Xnor),
        227 => Some(ThreeRegOp::Max),
        228 => Some(ThreeRegOp::MaxU),
        229 => Some(ThreeRegOp::Min),
        230 => Some(ThreeRegOp::MinU),
        _ => None,
    }
}

/// A register index $\mathbb{N}_{13}$. An enumeration, so that a value outside $\mathbb{N}_{13}$ is
/// unrepresentable.
///
/// Mirrors `PVM.RegIdx` (`Fin 13`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reg {
    /// Register 0.
    R0,
    /// Register 1.
    R1,
    /// Register 2.
    R2,
    /// Register 3.
    R3,
    /// Register 4.
    R4,
    /// Register 5.
    R5,
    /// Register 6.
    R6,
    /// Register 7.
    R7,
    /// Register 8.
    R8,
    /// Register 9.
    R9,
    /// Register 10.
    R10,
    /// Register 11.
    R11,
    /// Register 12.
    R12,
}

impl Reg {
    /// The register's index in $\mathbb{N}_{13}$.
    pub fn index(self) -> usize {
        match self {
            Reg::R0 => 0,
            Reg::R1 => 1,
            Reg::R2 => 2,
            Reg::R3 => 3,
            Reg::R4 => 4,
            Reg::R5 => 5,
            Reg::R6 => 6,
            Reg::R7 => 7,
            Reg::R8 => 8,
            Reg::R9 => 9,
            Reg::R10 => 10,
            Reg::R11 => 11,
            Reg::R12 => 12,
        }
    }
}

/// A register operand field.
pub type RegIdx = Reg;

/// A decoded instruction: one variant per argument format of GP §A.5, carrying the opcode and the
/// decoded operands. Immediates are stored sign-extended ($\mathcal{X}$) as 64-bit values; offsets
/// $\imath + \mathcal{Z}(\dots)$ as exact integers (an `i128` holds every `usize` index plus a 32-bit offset).
///
/// Mirrors `PVM.Instr`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Instr {
    /// §A.5.1.
    NoArgs(NoArgsOp),
    /// §A.5.2: $\nu_X$.
    OneImm(OneImmOp, u64),
    /// §A.5.3: $r_A$, $\nu_X$.
    RegExtImm(RegExtImmOp, RegIdx, u64),
    /// §A.5.4: $\nu_X$, $\nu_Y$.
    TwoImm(TwoImmOp, u64, u64),
    /// §A.5.5: offset $\nu_X$.
    OneOffset(OneOffsetOp, i128),
    /// §A.5.6: $r_A$, $\nu_X$.
    RegImm(RegImmOp, RegIdx, u64),
    /// §A.5.7: $r_A$, $\nu_X$, $\nu_Y$.
    RegTwoImm(RegTwoImmOp, RegIdx, u64, u64),
    /// §A.5.8: $r_A$, $\nu_X$, offset $\nu_Y$.
    RegImmOffset(RegImmOffsetOp, RegIdx, u64, i128),
    /// §A.5.9: $r_D$, $r_A$.
    TwoReg(TwoRegOp, RegIdx, RegIdx),
    /// §A.5.10: $r_A$, $r_B$, $\nu_X$.
    TwoRegImm(TwoRegImmOp, RegIdx, RegIdx, u64),
    /// §A.5.11: $r_A$, $r_B$, offset $\nu_X$.
    TwoRegOffset(TwoRegOffsetOp, RegIdx, RegIdx, i128),
    /// §A.5.12: $r_A$, $r_B$, $\nu_X$, $\nu_Y$.
    TwoRegTwoImm(TwoRegTwoImmOp, RegIdx, RegIdx, u64, u64),
    /// §A.5.13: $r_A$, $r_B$, $r_D$.
    ThreeReg(ThreeRegOp, RegIdx, RegIdx, RegIdx),
}

/// $\min(12, x)$, the register index of every register operand in GP §A.5.
///
/// Refines `PVM.regIdx`.
pub fn reg_idx(x: u8) -> RegIdx {
    match x {
        0 => Reg::R0,
        1 => Reg::R1,
        2 => Reg::R2,
        3 => Reg::R3,
        4 => Reg::R4,
        5 => Reg::R5,
        6 => Reg::R6,
        7 => Reg::R7,
        8 => Reg::R8,
        9 => Reg::R9,
        10 => Reg::R10,
        11 => Reg::R11,
        _ => Reg::R12,
    }
}

/// $\max(0, a - b)$ on naturals. Written out rather than `saturating_sub`, to stay in the
/// arithmetic Aeneas models directly.
#[allow(clippy::manual_saturating_arithmetic, clippy::implicit_saturating_sub)]
fn sub_sat(a: usize, b: usize) -> usize {
    if a >= b {
        a - b
    } else {
        0
    }
}

/// $\min(4, x)$, the cap on immediate lengths.
fn min4(x: usize) -> usize {
    if x < 4 {
        x
    } else {
        4
    }
}

/// $\imath + \mathcal{Z}_n(\mathcal{E}_n^{-1}(\zeta_{\imath+\text{off} \dots+n}))$, an offset relative to the
/// instruction at `i`, for `n ≤ 4`.
///
/// Refines `PVM.Program.offsetAt P i (i + off) n`.
pub fn offset_at(code: &[u8], i: usize, off: usize, n: usize) -> i128 {
    let a = read_le(code, i, off, n);
    let base = i as i128;
    if n == 0 {
        return base;
    }
    let half: u64 = 1u64 << (8 * n - 1); // 2^(8n-1)
    if a < half {
        base + a as i128
    } else {
        base + a as i128 - 2 * half as i128
    }
}

/// Decode the instruction at opcode index `i` (GP §A.5), with $\ell = \text{skip}(i)$. Returns `None`
/// when $\zeta_i \notin U$.
///
/// Refines `PVM.Program.decode P i`.
pub fn decode(code: &[u8], mask: &[bool], i: usize) -> Option<Instr> {
    let op = zeta(code, i, 0);
    let l = skip(mask, i);
    let b1 = zeta(code, i, 1);
    let lo = reg_idx(b1 % 16);
    let hi = reg_idx(b1 / 16);
    match format_of(op) {
        None => None,
        Some(ArgFormat::NoArgs) => match no_args_op_of(op) {
            Some(o) => Some(Instr::NoArgs(o)),
            None => None,
        },
        Some(ArgFormat::OneImm) => match one_imm_op_of(op) {
            Some(o) => Some(Instr::OneImm(o, imm_at(code, i, 1, min4(l)))),
            None => None,
        },
        Some(ArgFormat::RegExtImm) => match reg_ext_imm_op_of(op) {
            Some(o) => Some(Instr::RegExtImm(o, lo, read_le(code, i, 2, 8))),
            None => None,
        },
        Some(ArgFormat::TwoImm) => match two_imm_op_of(op) {
            Some(o) => {
                let lx = min4((b1 % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 1));
                Some(Instr::TwoImm(
                    o,
                    imm_at(code, i, 2, lx),
                    imm_at(code, i, 2 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::OneOffset) => match one_offset_op_of(op) {
            Some(o) => Some(Instr::OneOffset(o, offset_at(code, i, 1, min4(l)))),
            None => None,
        },
        Some(ArgFormat::RegImm) => match reg_imm_op_of(op) {
            Some(o) => Some(Instr::RegImm(
                o,
                lo,
                imm_at(code, i, 2, min4(sub_sat(l, 1))),
            )),
            None => None,
        },
        Some(ArgFormat::RegTwoImm) => match reg_two_imm_op_of(op) {
            Some(o) => {
                let lx = min4((b1 / 16 % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 1));
                Some(Instr::RegTwoImm(
                    o,
                    lo,
                    imm_at(code, i, 2, lx),
                    imm_at(code, i, 2 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::RegImmOffset) => match reg_imm_offset_op_of(op) {
            Some(o) => {
                let lx = min4((b1 / 16 % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 1));
                Some(Instr::RegImmOffset(
                    o,
                    lo,
                    imm_at(code, i, 2, lx),
                    offset_at(code, i, 2 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::TwoReg) => match two_reg_op_of(op) {
            Some(o) => Some(Instr::TwoReg(o, lo, hi)),
            None => None,
        },
        Some(ArgFormat::TwoRegImm) => match two_reg_imm_op_of(op) {
            Some(o) => Some(Instr::TwoRegImm(
                o,
                lo,
                hi,
                imm_at(code, i, 2, min4(sub_sat(l, 1))),
            )),
            None => None,
        },
        Some(ArgFormat::TwoRegOffset) => match two_reg_offset_op_of(op) {
            Some(o) => Some(Instr::TwoRegOffset(
                o,
                lo,
                hi,
                offset_at(code, i, 2, min4(sub_sat(l, 1))),
            )),
            None => None,
        },
        Some(ArgFormat::TwoRegTwoImm) => match two_reg_two_imm_op_of(op) {
            Some(o) => {
                let lx = min4((zeta(code, i, 2) % 8) as usize);
                let ly = min4(sub_sat(sub_sat(l, lx), 2));
                Some(Instr::TwoRegTwoImm(
                    o,
                    lo,
                    hi,
                    imm_at(code, i, 3, lx),
                    imm_at(code, i, 3 + lx, ly),
                ))
            }
            None => None,
        },
        Some(ArgFormat::ThreeReg) => match three_reg_op_of(op) {
            Some(o) => Some(Instr::ThreeReg(o, lo, hi, reg_idx(zeta(code, i, 2) % 16))),
            None => None,
        },
    }
}
