import Spec.BlockImport
import Spec.BlockStats
import Spec.BlockBalance
import Spec.BlockImportAssembly
import Spec.BlockImportClosed
import Bridge.JamBlock
import Refines.JamBlock.Inv
import Refines.JamBlock.Encode
import Refines.JamBlock.Params
import Refines.JamBlock.ImportHelpers
import Refines.JamBlock.Anchor
import Refines.JamBlock.StagesPre
import Refines.JamBlock.Inputs
import Refines.JamBlock.StageGuarantees
import Refines.JamBlock.StageHeader
import Refines.JamBlock.Spine
import Refines.JamBlock.StagesPost
import Refines.JamBlock.StageInv
import Refines.JamBlock.Assembly
import Refines.JamBlock.Discharge
import Refines.JamBlock.Closed
import Refines.JamBlock.Wrapper
import Refines.JamBlock.StateInvChain
import Refines.JamBlock.Chain
import Refines.JamBlock.ChainWrapper
import Spec.BlockImportChain
import Bridge.JamBlockState
import Bridge.JamBlockError
import Bridge.JamBlockType
import Refines.JamBlock.Serialize
import Refines.JamBlock.StateRoot
import Refines.JamBlock.Decoded
import Refines.JamBlock.TraceSorted

/-! # jam-block: block import (`JAM.importBlockWith`)

Aggregator for the jam-block refinement proofs.
* Step 1 so far: the Spec-layer split of `importBlockWith` at the guarantees transition
  (`Spec.BlockImport.importBlockWith_eq`).
* `Refines.JamBlock.header_hash_spec`, `header_hash_blake2b`: $\mathcal{H}(\mathcal{E}(\mathbf{H}))$ =
  jam-lean's `JAM.Header.hash`.
* `Refines.JamBlock.StateRoot.serialize_state_spec`, `state_root_spec` (`state_root_blake2b`,
  `state_root_model`, `state_root_empty`): $T(\sigma)$ and $M_\sigma(\sigma)$ = jam-lean's `JAM.State.serialize`
  and `JAM.State.root` of `Bridge.Block.stateOf`. -/
