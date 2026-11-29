//! The gas model (GP v0.8.1 §A.9–§A.10 and jam-lean's `PVM.Gas`): instruction and block costs.
//! Each function is proved equal to its jam-lean definition in `lean/Refines/JamPvm/Gas.lean`.

/// One cell of the gas cost table of GP §A.10, before evaluation (jam-lean's `PVM.CostExpr`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CostExpr {
    /// A literal number.
    Const(u64),
    /// $\mathfrak{P}(a, b)$: `a` if the instruction's source and destination registers overlap,
    /// else `b`.
    Overlap(u64, u64),
    /// $\mathfrak{P}_S(a, b)$: `a` if $r_A = r_D$, else `b`.
    OverlapShift(u64, u64),
    /// $\mathfrak{m}$, the cost of a memory access.
    Memory,
    /// $\mathfrak{b}$, the cost of a branch.
    Branch,
}

/// A row of the gas cost table: $(\check{c}, \check{d}, \check{x}_A, \check{x}_L, \check{x}_S,
/// \check{x}_M, \check{x}_D)$ (GP §A.10; jam-lean's `PVM.CostRow`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CostRow {
    /// $\check{c}$: cycles to finish execution.
    pub cycles: CostExpr,
    /// $\check{d}$: decode slots.
    pub decode_slots: CostExpr,
    /// $\check{x}_A$: ALU units.
    pub alu: CostExpr,
    /// $\check{x}_L$: load units.
    pub load: CostExpr,
    /// $\check{x}_S$: store units.
    pub store: CostExpr,
    /// $\check{x}_M$: multiply units.
    pub mul: CostExpr,
    /// $\check{x}_D$: divide units.
    pub div: CostExpr,
}

/// The gas cost table of GP §A.10 (`sec:gascosttables`), keyed by opcode, as written in the paper.
/// Generated from jam-lean's `PVM.Tables.costRow?` (139 rows); `None` for opcodes outside $U$.
///
/// Refines `PVM.costRow? op`.
#[rustfmt::skip]
pub fn cost_row(op: u8) -> Option<CostRow> {
    match op {
        0 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // trap
        1 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // fallthrough
        2 => Some(CostRow { cycles: CostExpr::Const(40), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // unlikely
        10 => Some(CostRow { cycles: CostExpr::Const(100), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // ecalli
        20 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(2), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_imm_64
        30 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_u8
        31 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_u16
        32 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_u32
        33 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_u64
        40 => Some(CostRow { cycles: CostExpr::Const(15), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // jump
        50 => Some(CostRow { cycles: CostExpr::Const(22), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // jump_ind
        51 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_imm
        52 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_u8
        53 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_i8
        54 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_u16
        55 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_i16
        56 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_u32
        57 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_i32
        58 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_u64
        59 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_u8
        60 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_u16
        61 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_u32
        62 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_u64
        70 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_ind_u8
        71 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_ind_u16
        72 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_ind_u32
        73 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_imm_ind_u64
        80 => Some(CostRow { cycles: CostExpr::Const(15), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_imm_jump
        81 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_eq_imm
        82 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_ne_imm
        83 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_lt_u_imm
        84 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_le_u_imm
        85 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_ge_u_imm
        86 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_gt_u_imm
        87 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_lt_s_imm
        88 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_le_s_imm
        89 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_ge_s_imm
        90 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_gt_s_imm
        100 => Some(CostRow { cycles: CostExpr::Const(0), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // move_reg
        101 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // count_set_bits_64
        102 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // count_set_bits_32
        103 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // leading_zero_bits_64
        104 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // leading_zero_bits_32
        105 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(2), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // trailing_zero_bits_64
        106 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(2), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // trailing_zero_bits_32
        107 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // sign_extend_8
        108 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // sign_extend_16
        109 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // zero_extend_16
        110 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // reverse_bytes
        120 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_ind_u8
        121 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_ind_u16
        122 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_ind_u32
        123 => Some(CostRow { cycles: CostExpr::Const(25), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(1), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // store_ind_u64
        124 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_u8
        125 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_i8
        126 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_u16
        127 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_i16
        128 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_u32
        129 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_i32
        130 => Some(CostRow { cycles: CostExpr::Memory, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(1), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_ind_u64
        131 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // add_imm_32
        132 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // and_imm
        133 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // xor_imm
        134 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // or_imm
        135 => Some(CostRow { cycles: CostExpr::Const(4), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_imm_32
        136 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // set_lt_u_imm
        137 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // set_lt_s_imm
        138 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_l_imm_32
        139 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_r_imm_32
        140 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shar_r_imm_32
        141 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // neg_add_imm_32
        142 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // set_gt_u_imm
        143 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // set_gt_s_imm
        144 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_l_imm_alt_32
        145 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_r_imm_alt_32
        146 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shar_r_imm_alt_32
        147 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // cmov_iz_imm
        148 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // cmov_nz_imm
        149 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // add_imm_64
        150 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_imm_64
        151 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_l_imm_64
        152 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_r_imm_64
        153 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shar_r_imm_64
        154 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // neg_add_imm_64
        155 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_l_imm_alt_64
        156 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_r_imm_alt_64
        157 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shar_r_imm_alt_64
        158 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_r_64_imm
        159 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_r_64_imm_alt
        160 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_r_32_imm
        161 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_r_32_imm_alt
        170 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_eq
        171 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_ne
        172 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_lt_u
        173 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_lt_s
        174 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_ge_u
        175 => Some(CostRow { cycles: CostExpr::Branch, decode_slots: CostExpr::Const(1), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // branch_ge_s
        180 => Some(CostRow { cycles: CostExpr::Const(22), decode_slots: CostExpr::Const(1), alu: CostExpr::Const(0), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // load_imm_jump_ind
        190 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // add_32
        191 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // sub_32
        192 => Some(CostRow { cycles: CostExpr::Const(4), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_32
        193 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // div_u_32
        194 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // div_s_32
        195 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // rem_u_32
        196 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // rem_s_32
        197 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::OverlapShift(3, 4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_l_32
        198 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::OverlapShift(3, 4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_r_32
        199 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::OverlapShift(3, 4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shar_r_32
        200 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // add_64
        201 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // sub_64
        202 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_64
        203 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // div_u_64
        204 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // div_s_64
        205 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // rem_u_64
        206 => Some(CostRow { cycles: CostExpr::Const(60), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(1) }), // rem_s_64
        207 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::OverlapShift(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_l_64
        208 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::OverlapShift(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shlo_r_64
        209 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::OverlapShift(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // shar_r_64
        210 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // and
        211 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // xor
        212 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::Overlap(1, 2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // or
        213 => Some(CostRow { cycles: CostExpr::Const(4), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_upper_s_s
        214 => Some(CostRow { cycles: CostExpr::Const(4), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_upper_u_u
        215 => Some(CostRow { cycles: CostExpr::Const(6), decode_slots: CostExpr::Const(4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(1), div: CostExpr::Const(0) }), // mul_upper_s_u
        216 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // set_lt_u
        217 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // set_lt_s
        218 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // cmov_iz
        219 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(2), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // cmov_nz
        220 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::OverlapShift(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_l_64
        221 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::OverlapShift(3, 4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_l_32
        222 => Some(CostRow { cycles: CostExpr::Const(1), decode_slots: CostExpr::OverlapShift(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_r_64
        223 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::OverlapShift(3, 4), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // rot_r_32
        224 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // and_inv
        225 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Const(3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // or_inv
        226 => Some(CostRow { cycles: CostExpr::Const(2), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // xnor
        227 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // max
        228 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // max_u
        229 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // min
        230 => Some(CostRow { cycles: CostExpr::Const(3), decode_slots: CostExpr::Overlap(2, 3), alu: CostExpr::Const(1), load: CostExpr::Const(0), store: CostExpr::Const(0), mul: CostExpr::Const(0), div: CostExpr::Const(0) }), // min_u
        _ => None,
    }
}

use crate::instr::{Instr, Reg, RegIdx, RegImmOffsetOp, RegImmOp, ThreeRegOp, TwoRegImmOp};

/// The bit of register `r` in a register set, $2^r$ (jam-lean's `RegSet` bit mask over
/// $\mathbb{N}_{13}$).
pub fn reg_bit(r: Reg) -> u16 {
    match r {
        Reg::R0 => 1,
        Reg::R1 => 2,
        Reg::R2 => 4,
        Reg::R3 => 8,
        Reg::R4 => 16,
        Reg::R5 => 32,
        Reg::R6 => 64,
        Reg::R7 => 128,
        Reg::R8 => 256,
        Reg::R9 => 512,
        Reg::R10 => 1024,
        Reg::R11 => 2048,
        Reg::R12 => 4096,
    }
}

/// $\{a\}$, as jam-lean's `RegSet.ofList [a]` builds it.
fn set1(a: RegIdx) -> u16 {
    0 | reg_bit(a)
}

/// $\{a, b\}$, as `RegSet.ofList [a, b]` builds it.
fn set2(a: RegIdx, b: RegIdx) -> u16 {
    (0 | reg_bit(a)) | reg_bit(b)
}

/// $\{a, b, d\}$, as `RegSet.ofList [a, b, d]` builds it.
fn set3(a: RegIdx, b: RegIdx, d: RegIdx) -> u16 {
    ((0 | reg_bit(a)) | reg_bit(b)) | reg_bit(d)
}

/// $\check{s}$: the registers an instruction reads (GP §A.9), as a bit mask.
///
/// Refines `PVM.Instr.src`.
pub fn src(ins: &Instr) -> u16 {
    match *ins {
        Instr::NoArgs(_) => 0,
        Instr::OneImm(_, _) => 0,
        Instr::RegExtImm(_, _, _) => 0,
        Instr::TwoImm(_, _, _) => 0,
        Instr::OneOffset(_, _) => 0,
        Instr::RegImm(op, a, _) => match op {
            RegImmOp::JumpInd
            | RegImmOp::StoreU8
            | RegImmOp::StoreU16
            | RegImmOp::StoreU32
            | RegImmOp::StoreU64 => set1(a),
            _ => 0,
        },
        Instr::RegTwoImm(_, a, _, _) => set1(a),
        Instr::RegImmOffset(op, a, _, _) => match op {
            RegImmOffsetOp::LoadImmJump => 0,
            _ => set1(a),
        },
        Instr::TwoReg(_, _, a) => set1(a),
        Instr::TwoRegImm(op, a, b, _) => match op {
            TwoRegImmOp::StoreIndU8
            | TwoRegImmOp::StoreIndU16
            | TwoRegImmOp::StoreIndU32
            | TwoRegImmOp::StoreIndU64 => set2(a, b),
            TwoRegImmOp::CmovIzImm | TwoRegImmOp::CmovNzImm => set2(a, b),
            _ => set1(b),
        },
        Instr::TwoRegOffset(_, a, b, _) => set2(a, b),
        Instr::TwoRegTwoImm(_, _, b, _, _) => set1(b),
        Instr::ThreeReg(op, a, b, d) => match op {
            ThreeRegOp::CmovIz | ThreeRegOp::CmovNz => set3(a, b, d),
            _ => set2(a, b),
        },
    }
}

/// $\check{r}$: the registers an instruction writes (GP §A.9), as a bit mask.
///
/// Refines `PVM.Instr.dst`.
pub fn dst(ins: &Instr) -> u16 {
    match *ins {
        Instr::NoArgs(_) => 0,
        Instr::OneImm(_, _) => 0,
        Instr::RegExtImm(_, a, _) => set1(a),
        Instr::TwoImm(_, _, _) => 0,
        Instr::OneOffset(_, _) => 0,
        Instr::RegImm(op, a, _) => match op {
            RegImmOp::JumpInd
            | RegImmOp::StoreU8
            | RegImmOp::StoreU16
            | RegImmOp::StoreU32
            | RegImmOp::StoreU64 => 0,
            _ => set1(a),
        },
        Instr::RegTwoImm(_, _, _, _) => 0,
        Instr::RegImmOffset(op, a, _, _) => match op {
            RegImmOffsetOp::LoadImmJump => set1(a),
            _ => 0,
        },
        Instr::TwoReg(_, d, _) => set1(d),
        Instr::TwoRegImm(op, a, _, _) => match op {
            TwoRegImmOp::StoreIndU8
            | TwoRegImmOp::StoreIndU16
            | TwoRegImmOp::StoreIndU32
            | TwoRegImmOp::StoreIndU64 => 0,
            _ => set1(a),
        },
        Instr::TwoRegOffset(_, _, _, _) => 0,
        Instr::TwoRegTwoImm(_, a, _, _, _) => set1(a),
        Instr::ThreeReg(_, _, _, d) => set1(d),
    }
}

/// The $(r_A, r_D)$ operands that $\mathfrak{P}_S$ compares, for the formats that have both.
///
/// Refines `PVM.Instr.regsAD?`.
pub fn regs_ad(ins: &Instr) -> Option<(RegIdx, RegIdx)> {
    match *ins {
        Instr::TwoReg(_, d, a) => Some((a, d)),
        Instr::ThreeReg(_, a, _, d) => Some((a, d)),
        _ => None,
    }
}

/// The static target of a branch ($\imath_{\text{target}}$ in $\mathfrak{b}$, GP §A.10).
///
/// Refines `PVM.Instr.branchTarget?`.
pub fn branch_target(ins: &Instr) -> Option<i128> {
    match *ins {
        Instr::RegImmOffset(_, _, _, y) => Some(y),
        Instr::TwoRegOffset(_, _, _, x) => Some(x),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// The pipeline simulation 𝔛 (GP §A.9; jam-lean's `PVM.Sim`)
// ---------------------------------------------------------------------------------------------

/// Execution-unit counts $\mathbb{E} = (A, L, S, M, D)$ (GP §A.9; jam-lean's `PVM.Units`).
#[derive(Clone, Copy)]
pub struct Units {
    /// ALU units.
    pub alu: u64,
    /// Load units.
    pub load: u64,
    /// Store units.
    pub store: u64,
    /// Multiply units.
    pub mul: u64,
    /// Divide units.
    pub div: u64,
}

/// $a - b$ memberwise, truncated at 0 like jam-lean's `Nat` subtraction.
fn sat_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        0
    }
}

/// $a + b$ memberwise (jam-lean's `Units` `+`).
pub fn units_add(a: Units, b: Units) -> Units {
    Units {
        alu: a.alu + b.alu,
        load: a.load + b.load,
        store: a.store + b.store,
        mul: a.mul + b.mul,
        div: a.div + b.div,
    }
}

/// $a - b$ memberwise, truncated at 0 (jam-lean's `Units` `-`).
pub fn units_sub(a: Units, b: Units) -> Units {
    Units {
        alu: sat_sub(a.alu, b.alu),
        load: sat_sub(a.load, b.load),
        store: sat_sub(a.store, b.store),
        mul: sat_sub(a.mul, b.mul),
        div: sat_sub(a.div, b.div),
    }
}

/// $a \le b$ memberwise (jam-lean's `Units.le`).
pub fn units_le(a: Units, b: Units) -> bool {
    a.alu <= b.alu && a.load <= b.load && a.store <= b.store && a.mul <= b.mul && a.div <= b.div
}

/// The zero tuple (jam-lean's `Units.zero`).
pub fn units_zero() -> Units {
    Units { alu: 0, load: 0, store: 0, mul: 0, div: 0 }
}

/// The initial units $(4, 4, 4, 1, 1)$ (jam-lean's `Units.initial`).
pub fn units_initial() -> Units {
    Units { alu: 4, load: 4, store: 4, mul: 1, div: 1 }
}

/// Reorder-buffer entry states $\{\text{DEC}, \text{WAIT}, \text{EXE}, \text{FIN}, \emptyset\}$
/// (jam-lean's `PVM.RobState`).
#[derive(Clone, Copy)]
pub enum RobState {
    /// DEC.
    Dec,
    /// WAIT.
    Wait,
    /// EXE.
    Exe,
    /// FIN.
    Fin,
    /// $\emptyset$.
    Empty,
}

/// Whether a state is $\emptyset$ (a plain `match`, so the proofs need no `PartialEq`).
fn is_empty(s: RobState) -> bool {
    match s {
        RobState::Empty => true,
        _ => false,
    }
}

/// A reorder-buffer entry $(s, c, p, r, t)$ (GP §A.9; jam-lean's `PVM.RobEntry`).
pub struct RobEntry {
    /// $s$, the state.
    pub state: RobState,
    /// $c$, the cycles left.
    pub cycles: u64,
    /// $p$, the indices of the entries it depends on.
    pub deps: Vec<usize>,
    /// $r$, the clobbered registers (bit mask).
    pub regs: u16,
    /// $t$, the execution units used.
    pub units: Units,
}

/// A simulation state $(\imath, c, d, e, t, \mathbf{r})$ (GP §A.9; jam-lean's `PVM.SimState`).
pub struct SimState {
    /// $\imath$, the next instruction to decode, or $\emptyset$.
    pub pc: Option<usize>,
    /// $c$, the cycle counter.
    pub cycle: u64,
    /// $d$, decode slots left in this cycle.
    pub decode_slots: u64,
    /// $e$, instructions still allowed to start this cycle.
    pub start_slots: u64,
    /// $t$, available execution units.
    pub units: Units,
    /// $\mathbf{r}$, the reorder buffer.
    pub rob: Vec<RobEntry>,
}

/// $\mathbf{x}^{\text{init}} = (\imath, 0, 4, 5, (4, 4, 4, 1, 1), [])$ (GP eq. `gascostforblock`).
///
/// Refines `PVM.Sim.init i`.
pub fn sim_init(i: usize) -> SimState {
    SimState {
        pc: Some(i),
        cycle: 0,
        decode_slots: 4,
        start_slots: 5,
        units: units_initial(),
        rob: Vec::new(),
    }
}

/// $l$, the number of live entries (state not $\emptyset$) in the reorder buffer.
///
/// Refines `PVM.Sim.live x`.
pub fn live(x: &SimState) -> usize {
    let mut n = 0;
    let mut j = 0;
    while j < x.rob.len() {
        if !is_empty(x.rob[j].state) {
            n += 1;
        }
        j += 1;
    }
    n
}

// ---------------------------------------------------------------------------------------------
// Evaluating the cost table (GP §A.10)
// ---------------------------------------------------------------------------------------------

use crate::decode::decode;
use crate::operands::{skip, zeta};
use crate::program::Program;

/// The memory-access cost $\mathfrak{m}$ (GP §A.10; jam-lean's `PVM.memoryCost`).
pub const MEMORY_COST: u64 = 25;

/// $\zeta$ at an integer index: 0 for a negative index or one past the end of the code.
///
/// Refines `PVM.Program.zetaInt P t`.
pub fn zeta_int(code: &[u8], t: i128) -> u8 {
    if t < 0 {
        0
    } else if (t as u128) < (code.len() as u128) {
        code[t as usize]
    } else {
        0
    }
}

/// Whether an opcode is `unlikely` (2) or `trap` (0).
fn cheap(n: u8) -> bool {
    n == 2 || n == 0
}

/// $\mathfrak{b}(\mathbf{c}, \imath)$ (GP §A.10): 1 if $\zeta_{\imath+1+\text{skip}(\imath)}$ or
/// $\zeta_{\imath_{\text{target}}}$ is `unlikely` or `trap`, else 20.
///
/// Refines `PVM.Program.branchCost P i target`.
pub fn branch_cost(prog: &Program, i: usize, target: i128) -> u64 {
    let s = skip(prog.mask, i);
    if cheap(zeta(prog.code, i, 1 + s)) || cheap(zeta_int(prog.code, target)) {
        1
    } else {
        20
    }
}

/// Whether registers `a` and `b` are the same.
fn reg_eq(a: Reg, b: Reg) -> bool {
    reg_bit(a) == reg_bit(b)
}

/// Evaluate a cell of the cost table for the instruction `ins` at `i`.
///
/// Refines `PVM.Program.evalCost P i ins e`.
pub fn eval_cost(prog: &Program, i: usize, ins: &Instr, e: CostExpr) -> u64 {
    match e {
        CostExpr::Const(n) => n,
        CostExpr::Overlap(a, b) => {
            if src(ins) & dst(ins) != 0 {
                a
            } else {
                b
            }
        }
        CostExpr::OverlapShift(a, b) => match regs_ad(ins) {
            Some((ra, rd)) => {
                if reg_eq(ra, rd) {
                    a
                } else {
                    b
                }
            }
            None => b,
        },
        CostExpr::Memory => MEMORY_COST,
        CostExpr::Branch => {
            let t = match branch_target(ins) {
                Some(t) => t,
                None => -1,
            };
            branch_cost(prog, i, t)
        }
    }
}

/// The evaluated cost of one instruction: $\check{c}$, $\check{d}$, $\check{x}$ (jam-lean's
/// `PVM.InstrCost`).
#[derive(Clone, Copy)]
pub struct InstrCost {
    /// $\check{c}$, cycles.
    pub cycles: u64,
    /// $\check{d}$, decode slots.
    pub decode_slots: u64,
    /// $\check{x}$, execution units.
    pub units: Units,
}

/// $(\check{c}, \check{d}, \check{x})$ of the instruction at `i` (GP §A.10), if it decodes and its
/// opcode is in $U$.
///
/// Refines `PVM.Program.instrCost? P i`.
pub fn instr_cost(prog: &Program, i: usize) -> Option<(Instr, InstrCost)> {
    match decode(prog.code, prog.mask, i) {
        None => None,
        Some(ins) => match cost_row(zeta(prog.code, i, 0)) {
            None => None,
            Some(row) => {
                let c = InstrCost {
                    cycles: eval_cost(prog, i, &ins, row.cycles),
                    decode_slots: eval_cost(prog, i, &ins, row.decode_slots),
                    units: Units {
                        alu: eval_cost(prog, i, &ins, row.alu),
                        load: eval_cost(prog, i, &ins, row.load),
                        store: eval_cost(prog, i, &ins, row.store),
                        mul: eval_cost(prog, i, &ins, row.mul),
                        div: eval_cost(prog, i, &ins, row.div),
                    },
                };
                Some((ins, c))
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::decode;

    fn cost(code: &[u8], mask: &[bool], i: usize) -> Option<InstrCost> {
        let prog = Program { code, mask, jump_table: &[] };
        instr_cost(&prog, i).map(|(_, c)| c)
    }

    fn mask(s: &str) -> Vec<bool> {
        s.chars().map(|c| c == '1').collect()
    }

    #[test]
    fn cost_table_has_139_rows() {
        assert_eq!((0..=255u8).filter(|&op| cost_row(op).is_some()).count(), 139);
    }

    /// The table's opcodes are exactly the decoder's $U$, so `instr_cost`'s `cost_row` `None` arm is
    /// never reached for a decoded instruction.
    #[test]
    fn cost_table_covers_decoder() {
        for op in 0..=255u8 {
            let code = [op, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
            let m = mask("10000000000");
            assert_eq!(decode(&code, &m, 0).is_some(), cost_row(op).is_some(), "opcode {op}");
        }
    }

    #[test]
    fn trap_costs() {
        let c = cost(&[0], &[true], 0).unwrap();
        assert_eq!((c.cycles, c.decode_slots), (2, 1));
        assert!(units_le(c.units, units_zero()));
    }

    /// An opcode outside $U$ has no cost.
    #[test]
    fn undecodable_has_no_cost() {
        assert!(cost(&[3], &[true], 0).is_none());
        assert!(cost_row(3).is_none());
    }

    #[test]
    fn memory_cell() {
        // load_u8 r1, 0
        let c = cost(&[52, 1, 0], &mask("100"), 0).unwrap();
        assert_eq!(c.cycles, MEMORY_COST);
        assert_eq!((c.units.alu, c.units.load), (1, 1));
    }

    /// $\mathfrak{P}$: overlap through $r_A$, through $r_B$, and none.
    #[test]
    fn overlap_cell() {
        // add_64: c1 = rB·16 + rA, c2 = rD.
        assert_eq!(cost(&[200, 0x21, 1], &mask("100"), 0).unwrap().decode_slots, 1);
        assert_eq!(cost(&[200, 0x21, 2], &mask("100"), 0).unwrap().decode_slots, 1);
        assert_eq!(cost(&[200, 0x21, 3], &mask("100"), 0).unwrap().decode_slots, 2);
    }

    /// $\mathfrak{P}_S$ looks at $r_A = r_D$ only: $r_D = r_B$ is not enough.
    #[test]
    fn overlap_shift_cell() {
        assert_eq!(cost(&[197, 0x21, 1], &mask("100"), 0).unwrap().decode_slots, 3);
        assert_eq!(cost(&[197, 0x21, 2], &mask("100"), 0).unwrap().decode_slots, 4);
    }

    /// $\mathfrak{b}$: cheap via the next instruction alone, via the target alone, or neither.
    #[test]
    fn branch_cell() {
        // branch_eq r0 r1, +off; skip = 2, so the next instruction is at 3.
        assert_eq!(cost(&[170, 0x10, 3, 1], &mask("1001"), 0).unwrap().cycles, 20);
        assert_eq!(cost(&[170, 0x10, 3, 0], &mask("1001"), 0).unwrap().cycles, 1);
        assert_eq!(cost(&[170, 0x10, 4, 1, 2], &mask("10011"), 0).unwrap().cycles, 1);
        assert_eq!(cost(&[170, 0x10, 3, 2], &mask("1001"), 0).unwrap().cycles, 1);
        // A target outside the code, past it or before it, reads ζ = 0 (trap), so it is cheap.
        assert_eq!(cost(&[170, 0x10, 9, 1], &mask("1001"), 0).unwrap().cycles, 1);
        assert_eq!(cost(&[170, 0x10, 0xf0, 1], &mask("1001"), 0).unwrap().cycles, 1);
    }

    #[test]
    fn units_arithmetic() {
        let a = Units { alu: 1, load: 2, store: 3, mul: 1, div: 0 };
        let s = units_sub(a, units_initial());
        assert!(units_le(s, units_zero()));
        let t = units_add(a, a);
        assert_eq!((t.alu, t.load, t.store, t.mul, t.div), (2, 4, 6, 2, 0));
        assert!(units_le(a, t) && !units_le(t, a));
        assert_eq!(sat_sub(3, 5), 0);
        assert_eq!(sat_sub(5, 3), 2);
    }
}
