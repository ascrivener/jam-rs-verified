import PVM.Gas
import PVM.Tables

/-! # Characterisations of jam-lean's gas model (GP v0.8.1 §A.9–§A.10)

The refinement proofs in `Refines/JamPvm/Gas.lean` use only these lemmas, never jam-lean's
definitions directly. -/

namespace Spec.Pvm.Gas

open PVM PVM.Instr

/-! ## The cost table -/

/-- The gas cost table of GP §A.10, generated mechanically from jam-lean's `PVM.Tables.costRow?`
    (139 rows), the same generation that produced `crates/jam-pvm/src/gas.rs`'s `cost_row`. -/
def costTable : Nat → Option CostRow
  | 0 => some ⟨(.const 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- trap
  | 1 => some ⟨(.const 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- fallthrough
  | 2 => some ⟨(.const 40), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- unlikely
  | 10 => some ⟨(.const 100), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- ecalli
  | 20 => some ⟨(.const 1), (.const 2), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- load_imm_64
  | 30 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_u8
  | 31 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_u16
  | 32 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_u32
  | 33 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_u64
  | 40 => some ⟨(.const 15), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- jump
  | 50 => some ⟨(.const 22), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- jump_ind
  | 51 => some ⟨(.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- load_imm
  | 52 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_u8
  | 53 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_i8
  | 54 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_u16
  | 55 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_i16
  | 56 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_u32
  | 57 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_i32
  | 58 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_u64
  | 59 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_u8
  | 60 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_u16
  | 61 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_u32
  | 62 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_u64
  | 70 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_ind_u8
  | 71 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_ind_u16
  | 72 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_ind_u32
  | 73 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_imm_ind_u64
  | 80 => some ⟨(.const 15), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- load_imm_jump
  | 81 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_eq_imm
  | 82 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_ne_imm
  | 83 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_lt_u_imm
  | 84 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_le_u_imm
  | 85 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_ge_u_imm
  | 86 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_gt_u_imm
  | 87 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_lt_s_imm
  | 88 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_le_s_imm
  | 89 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_ge_s_imm
  | 90 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_gt_s_imm
  | 100 => some ⟨(.const 0), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- move_reg
  | 101 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- count_set_bits_64
  | 102 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- count_set_bits_32
  | 103 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- leading_zero_bits_64
  | 104 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- leading_zero_bits_32
  | 105 => some ⟨(.const 2), (.const 1), (.const 2), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- trailing_zero_bits_64
  | 106 => some ⟨(.const 2), (.const 1), (.const 2), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- trailing_zero_bits_32
  | 107 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- sign_extend_8
  | 108 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- sign_extend_16
  | 109 => some ⟨(.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- zero_extend_16
  | 110 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- reverse_bytes
  | 120 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_ind_u8
  | 121 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_ind_u16
  | 122 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_ind_u32
  | 123 => some ⟨(.const 25), (.const 1), (.const 1), (.const 0), (.const 1), (.const 0), (.const 0)⟩ -- store_ind_u64
  | 124 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_u8
  | 125 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_i8
  | 126 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_u16
  | 127 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_i16
  | 128 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_u32
  | 129 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_i32
  | 130 => some ⟨.memory, (.const 1), (.const 1), (.const 1), (.const 0), (.const 0), (.const 0)⟩ -- load_ind_u64
  | 131 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- add_imm_32
  | 132 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- and_imm
  | 133 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- xor_imm
  | 134 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- or_imm
  | 135 => some ⟨(.const 4), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_imm_32
  | 136 => some ⟨(.const 3), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- set_lt_u_imm
  | 137 => some ⟨(.const 3), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- set_lt_s_imm
  | 138 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_l_imm_32
  | 139 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_r_imm_32
  | 140 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shar_r_imm_32
  | 141 => some ⟨(.const 3), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- neg_add_imm_32
  | 142 => some ⟨(.const 3), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- set_gt_u_imm
  | 143 => some ⟨(.const 3), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- set_gt_s_imm
  | 144 => some ⟨(.const 2), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_l_imm_alt_32
  | 145 => some ⟨(.const 2), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_r_imm_alt_32
  | 146 => some ⟨(.const 2), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shar_r_imm_alt_32
  | 147 => some ⟨(.const 2), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- cmov_iz_imm
  | 148 => some ⟨(.const 2), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- cmov_nz_imm
  | 149 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- add_imm_64
  | 150 => some ⟨(.const 3), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_imm_64
  | 151 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_l_imm_64
  | 152 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_r_imm_64
  | 153 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shar_r_imm_64
  | 154 => some ⟨(.const 2), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- neg_add_imm_64
  | 155 => some ⟨(.const 1), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_l_imm_alt_64
  | 156 => some ⟨(.const 1), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_r_imm_alt_64
  | 157 => some ⟨(.const 1), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shar_r_imm_alt_64
  | 158 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_r_64_imm
  | 159 => some ⟨(.const 1), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_r_64_imm_alt
  | 160 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_r_32_imm
  | 161 => some ⟨(.const 2), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_r_32_imm_alt
  | 170 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_eq
  | 171 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_ne
  | 172 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_lt_u
  | 173 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_lt_s
  | 174 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_ge_u
  | 175 => some ⟨.branch, (.const 1), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- branch_ge_s
  | 180 => some ⟨(.const 22), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- load_imm_jump_ind
  | 190 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- add_32
  | 191 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- sub_32
  | 192 => some ⟨(.const 4), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_32
  | 193 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- div_u_32
  | 194 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- div_s_32
  | 195 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- rem_u_32
  | 196 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- rem_s_32
  | 197 => some ⟨(.const 2), (.overlapShift 3 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_l_32
  | 198 => some ⟨(.const 2), (.overlapShift 3 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_r_32
  | 199 => some ⟨(.const 2), (.overlapShift 3 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shar_r_32
  | 200 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- add_64
  | 201 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- sub_64
  | 202 => some ⟨(.const 3), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_64
  | 203 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- div_u_64
  | 204 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- div_s_64
  | 205 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- rem_u_64
  | 206 => some ⟨(.const 60), (.const 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 1)⟩ -- rem_s_64
  | 207 => some ⟨(.const 1), (.overlapShift 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_l_64
  | 208 => some ⟨(.const 1), (.overlapShift 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shlo_r_64
  | 209 => some ⟨(.const 1), (.overlapShift 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- shar_r_64
  | 210 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- and
  | 211 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- xor
  | 212 => some ⟨(.const 1), (.overlap 1 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- or
  | 213 => some ⟨(.const 4), (.const 4), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_upper_s_s
  | 214 => some ⟨(.const 4), (.const 4), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_upper_u_u
  | 215 => some ⟨(.const 6), (.const 4), (.const 1), (.const 0), (.const 0), (.const 1), (.const 0)⟩ -- mul_upper_s_u
  | 216 => some ⟨(.const 3), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- set_lt_u
  | 217 => some ⟨(.const 3), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- set_lt_s
  | 218 => some ⟨(.const 2), (.const 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- cmov_iz
  | 219 => some ⟨(.const 2), (.const 2), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- cmov_nz
  | 220 => some ⟨(.const 1), (.overlapShift 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_l_64
  | 221 => some ⟨(.const 2), (.overlapShift 3 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_l_32
  | 222 => some ⟨(.const 1), (.overlapShift 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_r_64
  | 223 => some ⟨(.const 2), (.overlapShift 3 4), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- rot_r_32
  | 224 => some ⟨(.const 2), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- and_inv
  | 225 => some ⟨(.const 2), (.const 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- or_inv
  | 226 => some ⟨(.const 2), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- xnor
  | 227 => some ⟨(.const 3), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- max
  | 228 => some ⟨(.const 3), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- max_u
  | 229 => some ⟨(.const 3), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- min
  | 230 => some ⟨(.const 3), (.overlap 2 3), (.const 1), (.const 0), (.const 0), (.const 0), (.const 0)⟩ -- min_u
  | _ => none

set_option maxRecDepth 100000 in
/-- jam-lean's cost table is `costTable` on every opcode, checked by kernel evaluation
    (`decide +kernel`, kernel evaluation only): a change to jam-lean's table fails this check. -/
theorem costRow?_eq_costTable : ∀ n : Fin 256, costRow? n.val = costTable n.val := by
  decide +kernel

/-! ## Register sets -/

theorem src_eq (i : Instr) : i.src = RegSet.ofList i.srcRegs := rfl
theorem dst_eq (i : Instr) : i.dst = RegSet.ofList i.dstRegs := rfl

theorem ofList_nil : (RegSet.ofList []).bits = 0 := rfl
theorem ofList_one (a : RegIdx) : (RegSet.ofList [a]).bits = 0 ||| 2 ^ a.val := rfl
theorem ofList_two (a b : RegIdx) :
    (RegSet.ofList [a, b]).bits = (0 ||| 2 ^ a.val) ||| 2 ^ b.val := rfl
theorem ofList_three (a b d : RegIdx) :
    (RegSet.ofList [a, b, d]).bits = ((0 ||| 2 ^ a.val) ||| 2 ^ b.val) ||| 2 ^ d.val := rfl

/-! ## $\check{s}$, per instruction format -/

theorem srcRegs_noArgs (o) : srcRegs (.noArgs o) = [] := rfl
theorem srcRegs_oneImm (o x) : srcRegs (.oneImm o x) = [] := rfl
theorem srcRegs_regExtImm (o a x) : srcRegs (.regExtImm o a x) = [] := rfl
theorem srcRegs_twoImm (o x y) : srcRegs (.twoImm o x y) = [] := rfl
theorem srcRegs_oneOffset (o x) : srcRegs (.oneOffset o x) = [] := rfl
theorem srcRegs_regImm (o a x) : srcRegs (.regImm o a x) =
    match o with
    | .jumpInd | .storeU8 | .storeU16 | .storeU32 | .storeU64 => [a]
    | _ => [] := rfl
theorem srcRegs_regTwoImm (o a x y) : srcRegs (.regTwoImm o a x y) = [a] := rfl
theorem srcRegs_regImmOffset (o a x y) :
    srcRegs (.regImmOffset o a x y) = if o = .loadImmJump then [] else [a] := rfl
theorem srcRegs_twoReg (o d a) : srcRegs (.twoReg o d a) = [a] := rfl
theorem srcRegs_twoRegImm (o a b x) : srcRegs (.twoRegImm o a b x) =
    match o with
    | .storeIndU8 | .storeIndU16 | .storeIndU32 | .storeIndU64 => [a, b]
    | .cmovIzImm | .cmovNzImm => [a, b]
    | _ => [b] := rfl
theorem srcRegs_twoRegOffset (o a b x) : srcRegs (.twoRegOffset o a b x) = [a, b] := rfl
theorem srcRegs_twoRegTwoImm (o a b x y) : srcRegs (.twoRegTwoImm o a b x y) = [b] := rfl
theorem srcRegs_threeReg (o a b d) : srcRegs (.threeReg o a b d) =
    match o with
    | .cmovIz | .cmovNz => [a, b, d]
    | _ => [a, b] := rfl

/-! ## $\check{r}$, per instruction format -/

theorem dstRegs_noArgs (o) : dstRegs (.noArgs o) = [] := rfl
theorem dstRegs_oneImm (o x) : dstRegs (.oneImm o x) = [] := rfl
theorem dstRegs_regExtImm (o a x) : dstRegs (.regExtImm o a x) = [a] := rfl
theorem dstRegs_twoImm (o x y) : dstRegs (.twoImm o x y) = [] := rfl
theorem dstRegs_oneOffset (o x) : dstRegs (.oneOffset o x) = [] := rfl
theorem dstRegs_regImm (o a x) : dstRegs (.regImm o a x) =
    match o with
    | .jumpInd | .storeU8 | .storeU16 | .storeU32 | .storeU64 => []
    | _ => [a] := rfl
theorem dstRegs_regTwoImm (o a x y) : dstRegs (.regTwoImm o a x y) = [] := rfl
theorem dstRegs_regImmOffset (o a x y) :
    dstRegs (.regImmOffset o a x y) = if o = .loadImmJump then [a] else [] := rfl
theorem dstRegs_twoReg (o d a) : dstRegs (.twoReg o d a) = [d] := rfl
theorem dstRegs_twoRegImm (o a b x) : dstRegs (.twoRegImm o a b x) =
    match o with
    | .storeIndU8 | .storeIndU16 | .storeIndU32 | .storeIndU64 => []
    | _ => [a] := rfl
theorem dstRegs_twoRegOffset (o a b x) : dstRegs (.twoRegOffset o a b x) = [] := rfl
theorem dstRegs_twoRegTwoImm (o a b x y) : dstRegs (.twoRegTwoImm o a b x y) = [a] := rfl
theorem dstRegs_threeReg (o a b d) : dstRegs (.threeReg o a b d) = [d] := rfl

/-! ## The operands $\mathfrak{P}_S$ and $\mathfrak{b}$ read -/

theorem regsAD?_twoReg (o d a) : regsAD? (.twoReg o d a) = some (a, d) := rfl
theorem regsAD?_threeReg (o a b d) : regsAD? (.threeReg o a b d) = some (a, d) := rfl
theorem regsAD?_other (i : Instr) (h1 : ∀ o d a, i ≠ .twoReg o d a)
    (h2 : ∀ o a b d, i ≠ .threeReg o a b d) : regsAD? i = none := by
  cases i <;> first | rfl | (exfalso; exact h1 _ _ _ rfl) | (exfalso; exact h2 _ _ _ _ rfl)

theorem branchTarget?_regImmOffset (o a x y) : branchTarget? (.regImmOffset o a x y) = some y := rfl
theorem branchTarget?_twoRegOffset (o a b x) : branchTarget? (.twoRegOffset o a b x) = some x := rfl
theorem branchTarget?_other (i : Instr) (h1 : ∀ o a x y, i ≠ .regImmOffset o a x y)
    (h2 : ∀ o a b x, i ≠ .twoRegOffset o a b x) : branchTarget? i = none := by
  cases i <;> first | rfl | (exfalso; exact h1 _ _ _ _ rfl) | (exfalso; exact h2 _ _ _ _ rfl)

/-! ## Units -/

theorem units_add (a b : Units) :
    a + b = ⟨a.alu + b.alu, a.load + b.load, a.store + b.store, a.mul + b.mul, a.div + b.div⟩ := rfl
theorem units_sub (a b : Units) :
    a - b = ⟨a.alu - b.alu, a.load - b.load, a.store - b.store, a.mul - b.mul, a.div - b.div⟩ := rfl
theorem units_le (a b : Units) : a.le b =
    (decide (a.alu ≤ b.alu) && decide (a.load ≤ b.load) && decide (a.store ≤ b.store) &&
      decide (a.mul ≤ b.mul) && decide (a.div ≤ b.div)) := rfl
theorem units_zero : Units.zero = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem units_initial : Units.initial = ⟨4, 4, 4, 1, 1⟩ := rfl

/-! ## The simulation state -/

theorem init_eq (i : Nat) : Sim.init i = ⟨some i, 0, 4, 5, ⟨4, 4, 4, 1, 1⟩, []⟩ := rfl

/-- $l$ counts the entries whose state is not $\emptyset$. -/
theorem live_eq (x : SimState) : Sim.live x = x.rob.countP (fun e => e.state != .none) := by
  unfold Sim.live
  suffices h : ∀ (l : List RobEntry) (n : Nat),
      l.foldl (fun n e => if e.state != .none then n + 1 else n) n = n + l.countP (fun e => e.state != .none) by
    simpa using h x.rob 0
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro n
    simp only [List.foldl_cons, List.countP_cons, ih]
    split <;> simp_all <;> omega

theorem depDone_eq (x : SimState) (k : Nat) :
    Sim.depDone x k = if h : k < x.rob.length then x.rob[k].cycles == 0 else true := rfl

/-- The condition $\mathfrak{S}$ tests on entry `j` (WAIT, units fit, dependencies done), read with
    a default outside the buffer. -/
def readyAt (x : SimState) (j : Nat) : Bool :=
  let e := x.rob.getD j default
  e.state == .wait && e.units.le x.units && e.deps.all (Sim.depDone x)

/-- $\mathfrak{S}(\mathbf{x})$ is the least index `j < |r|` with `readyAt x j`. -/
theorem readyToStart_val (x : SimState) :
    (Sim.readyToStart x).map (·.val) = (List.range x.rob.length).find? (readyAt x) := by
  have hr : List.range x.rob.length = (List.finRange x.rob.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  have hp : (readyAt x ∘ Fin.val) = fun (j : Fin x.rob.length) =>
      (x.rob[j].state == .wait && x.rob[j].units.le x.units && x.rob[j].deps.all (Sim.depDone x)) := by
    funext j
    simp [readyAt, List.getD_eq_getElem?_getD]
  unfold Sim.readyToStart
  rw [hr, List.find?_map, hp]

theorem startStep_eq (x : SimState) (n : Fin x.rob.length) :
    Sim.startStep x n = { x with
      startSlots := x.startSlots - 1
      units := x.units - x.rob[n].units
      rob := x.rob.modify n fun e => { e with state := .exe } } := rfl

/-! ## Evaluating the cost table -/

theorem zetaInt_eq (P : Program) (t : Int) :
    P.zetaInt t = if t < 0 then 0 else P.zeta t.toNat := rfl

theorem next_eq (P : Program) (i : Nat) : P.next i = i + 1 + P.skip i := rfl

/-- $\text{skip}(i) \le 24$. -/
theorem skip_le (P : Program) (i : Nat) : P.skip i ≤ 24 := by
  unfold Program.skip
  cases h : (List.range 24).find? fun j => P.maskExt (i + 1 + j) with
  | none => simp
  | some j =>
    have := List.mem_of_find?_eq_some h
    simp at this ⊢; omega

theorem branchCost_eq (P : Program) (i : Nat) (t : Int) :
    P.branchCost i t =
      if (P.zeta (P.next i) == 2 || P.zeta (P.next i) == 0) || (P.zetaInt t == 2 || P.zetaInt t == 0)
      then 1 else 20 := rfl

theorem evalCost_const (P : Program) (i : Nat) (ins : Instr) (n : Nat) :
    P.evalCost i ins (.const n) = n := rfl
theorem evalCost_overlap (P : Program) (i : Nat) (ins : Instr) (a b : Nat) :
    P.evalCost i ins (.overlap a b) = if ins.src.bits &&& ins.dst.bits != 0 then a else b := rfl
theorem evalCost_overlapShift (P : Program) (i : Nat) (ins : Instr) (a b : Nat) :
    P.evalCost i ins (.overlapShift a b) =
      match ins.regsAD? with
      | some (ra, rd) => if ra = rd then a else b
      | none => b := rfl
theorem evalCost_memory (P : Program) (i : Nat) (ins : Instr) :
    P.evalCost i ins .memory = 25 := rfl
theorem evalCost_branch (P : Program) (i : Nat) (ins : Instr) :
    P.evalCost i ins .branch = P.branchCost i ((ins.branchTarget?).getD (-1)) := rfl

theorem instrCost?_eq (P : Program) (i : Nat) :
    P.instrCost? i = (P.decode i).bind fun ins => (costRow? (P.zeta i)).map fun row =>
      (ins, ⟨P.evalCost i ins row.cycles, P.evalCost i ins row.decodeSlots,
        ⟨P.evalCost i ins row.alu, P.evalCost i ins row.load, P.evalCost i ins row.store,
          P.evalCost i ins row.mul, P.evalCost i ins row.div⟩⟩) := by
  unfold Program.instrCost?
  cases P.decode i <;> cases costRow? (P.zeta i) <;> rfl

end Spec.Pvm.Gas
