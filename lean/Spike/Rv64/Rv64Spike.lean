/-! Spike code, not part of any claim. add64_template assumes DecodeAddSpec and LpadReadable, and execute-level theorems inherit RiscvExtras' 70 axioms. See docs/spike-rv64.md. -/

import Rv64Spike.Spec
import Rv64Spike.Regs
import Rv64Spike.Decode
import Rv64Spike.Add64
