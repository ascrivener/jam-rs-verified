import Spec.BlockImport
import Spec.BlockStats
import Spec.BlockBalance
import Bridge.JamBlock
import Refines.JamBlock.Inv

/-! # jam-block: block import (`JAM.importBlockWith`)

Aggregator for the jam-block refinement proofs. Step 1 so far: the Spec-layer split of
`importBlockWith` at the guarantees transition (`Spec.BlockImport.importBlockWith_eq`). -/
