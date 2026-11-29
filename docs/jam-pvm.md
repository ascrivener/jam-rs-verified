# jam-pvm: PVM operand helpers (GP v0.8.1 Appendix A)

| Rust (`crates/jam-pvm`) | jam-lean | Theorem (`lean/Refines/JamPvm.lean`) |
|---|---|---|
| `jam_pvm::sext` | `PVM.Num.sext` ($\mathcal{X}_n$) | `Refines.JamPvm.sext_spec` |
| `jam_pvm::zeta` | `PVM.Program.zeta` ($\zeta$) | `Refines.JamPvm.zeta_spec` |
| `jam_pvm::mask_ext` | `PVM.Program.maskExt` | `Refines.JamPvm.mask_ext_spec` |
| `jam_pvm::skip` | `PVM.Program.skip` | `Refines.JamPvm.skip_spec` |
| `jam_pvm::read_le` | `PVM.Program.zetaLE` | `Refines.JamPvm.read_le_spec` |
| `jam_pvm::imm_at` | `PVM.Program.immAt` | `Refines.JamPvm.imm_at_spec` |
| `jam_pvm::instr::format_of`, `*_op_of` | `PVM.formatOf?`, `PVM.*Op.ofOpcode?` (opcode tables) | `Refines.JamPvm.format_of_spec`, `*_op_of_spec` |
| `jam_pvm::instr::offset_at` | `PVM.Program.offsetAt` | `Refines.JamPvm.offset_at_spec` |
| `jam_pvm::instr::decode` | `PVM.Program.decode` (all 13 formats) | `Refines.JamPvm.decode_spec` |

The PVM theorems (GP Appendix A) say the function returns without panicking and computes
jam-lean's value, for every input (`read_le`, `imm_at`, `offset_at`: operands of at most 8
octets). `decode` returns jam-lean's `Program.decode` at every index of every program, read through
`Bridge.Pvm.Instr.toLean`.
