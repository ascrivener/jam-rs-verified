# jam-pvm: PVM operand helpers and decoding (GP v0.8.1 Appendix A)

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
| `jam_pvm::instr::reg_idx`, `Reg::index` | `PVM.regIdx` ($\min(12, x)$) | `Refines.JamPvm.reg_idx_spec`, `reg_index_spec`, `reg_idx_index` |
| bridges | lossless | `Refines.JamPvm.reg_injective`, `instr_toLean_injective`, `argFormat_toLean_injective`, `byteArray_injective` |

The PVM theorems (GP Appendix A) say the function returns without panicking and computes
jam-lean's value, for every input (`read_le`, `imm_at`, `offset_at`: operands of at most 8
octets). `decode` returns jam-lean's `Program.decode` at every index of every program, read through
`Bridge.Pvm.Instr.toLean` (`Refines.JamPvm.decode_spec`). That bridge is proved injective
(`Refines.JamPvm.instr_toLean_injective`), so the decoded Rust instruction is the unique one with
jam-lean's image: same opcode, the same registers (a Rust `Reg` has 13 variants, so every register
operand is in $\mathbb{N}_{13}$ by type; `Refines.JamPvm.reg_injective`), immediates equal mod $2^{64}$ and
offsets equal as integers.

**Hypotheses.**

| Hypothesis | Carried by | Discharged by |
|---|---|---|
| `P.code = Bridge.Pvm.byteArray code`, `P.mask = mask.val.toArray` (`hc`, `hk`) | every `Refines.JamPvm` theorem over program data | not hypotheses to discharge: they name the jam-lean `Program` whose $\mathbf{c}$ and $\mathbf{k}$ the Rust slices hold (`byteArray` is injective, `Refines.JamPvm.byteArray_injective`). The proved deblob, later, will produce `P` from a blob |
| `n ≤ 8`, `off + n ≤ usize::MAX` | `Refines.JamPvm.read_le_spec`, `imm_at_spec`, `offset_at_spec` | inside `Refines.JamPvm.decode_spec`, whose calls use `n ≤ 8` and offsets `≤ 11`; `decode_spec` itself has only `hc`, `hk` |
