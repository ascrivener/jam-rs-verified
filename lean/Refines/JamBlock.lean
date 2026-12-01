import Spec.BlockImport
import Spec.BlockStats
import Spec.BlockBalance
import Bridge.JamBlock
import Refines.JamBlock.Inv
import Refines.JamBlock.Encode
import Refines.JamBlock.Params
import Bridge.JamBlockState
import Refines.JamBlock.Serialize
import Refines.JamBlock.StateRoot

/-! # jam-block: block import (`JAM.importBlockWith`)

Aggregator for the jam-block refinement proofs.
* Step 1 so far: the Spec-layer split of `importBlockWith` at the guarantees transition
  (`Spec.BlockImport.importBlockWith_eq`).
* `Refines.JamBlock.header_hash_spec`, `header_hash_blake2b`: $\mathcal{H}(\mathcal{E}(\mathbf{H}))$ =
  jam-lean's `JAM.Header.hash`.
* `Refines.JamBlock.StateRoot.serialize_state_spec`, `state_root_spec` (`state_root_blake2b`,
  `state_root_model`, `state_root_empty`): $T(\sigma)$ and $M_\sigma(\sigma)$ = jam-lean's `JAM.State.serialize`
  and `JAM.State.root` of `Bridge.Block.stateOf`. -/
