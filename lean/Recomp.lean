import Recomp.Core.Isa
import Recomp.Core.Relation
import Recomp.Core.Obligations
import Recomp.Core.Core
import Recomp.Core.Simulation
import Recomp.Core.Determinacy
import Recomp.Core.Backend
import Spec.Recomp.Invocation
import Spec.Recomp.Congr
import Spec.Recomp.Walk
import Spec.Recomp.AluBv
import Spec.Recomp.Mem
import Spec.Recomp.Control
import Recomp.Toy.Witness

/-! The recompiler's target-neutral core (`docs/recompiler-core.md`). `AxiomCheck.lean` imports
    this file and fails if any module under `Recomp/` is missing from it. -/
