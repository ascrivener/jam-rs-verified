import BinarySpike.Basic
import BinarySpike.Code.DecodeLe
import BinarySpike.Code.DivS64
import BinarySpike.Code.LeadingOnes
import BinarySpike.DecodeLe
import BinarySpike.DivS64
import BinarySpike.LeadingOnes
import BinarySpike.Code.Trampoline
import BinarySpike.Trampoline
import BinarySpike.Code.PageLen
import BinarySpike.Code.CopyBytes
import BinarySpike.ExecBuf

/-! The binary-proof spike (docs/spike-binary.md): rustc's ARM64 output, proved equal to the Aeneas
translation of the same Rust function over LNSym. -/
