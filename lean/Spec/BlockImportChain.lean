import JAM.BlockImport

/-! # Block import along a chain of blocks

`importChainWith P c chain σ Bs` imports the blocks `Bs` one after the other with jam-lean's
`importBlockWith`, starting from `σ` with the retained headers `chain`, and stops at the first
rejection. Each imported header is appended to the retained headers, so it is the next block's
parent (`Chain.ancestors` is "oldest first, ending with its parent", `JAM/BlockImport.lean`).

The retained headers only grow. jam-lean's `Chain` is an unbounded list of headers; the paper's
ancestor set $\mathbf{A}$ (§11.4.1) need only reach back $L$ timeslots, so an importer may keep fewer.
This fold keeps all of them. -/

namespace Spec.BlockImport

open JAM

/-- jam-lean's block import over a list of blocks: each block on the previous block's posterior
    state, its header appended to the retained headers; the traces in block order. -/
def importChainWith (P : Params) (c : Crypto) : Chain → State → List Block →
    Except BlockError (State × List ImportTrace)
  | _, σ, [] => .ok (σ, [])
  | ch, σ, B :: Bs => do
      let (σ', t) ← importBlockWith P c ch σ B
      let (σ'', ts) ← importChainWith P c ⟨ch.ancestors ++ [B.header]⟩ σ' Bs
      pure (σ'', t :: ts)

theorem importChainWith_nil (P : Params) (c : Crypto) (ch : Chain) (σ : State) :
    importChainWith P c ch σ [] = .ok (σ, []) := rfl

/-- One step: if the first block is rejected, so is the chain, with the same error. -/
theorem importChainWith_cons_error {P : Params} {c : Crypto} {ch : Chain} {σ : State} {B : Block}
    (Bs : List Block) {e : BlockError} (h : importBlockWith P c ch σ B = .error e) :
    importChainWith P c ch σ (B :: Bs) = .error e := by
  simp only [importChainWith, h]; rfl

/-- One step: if the first block is accepted, the chain continues from its posterior state. -/
theorem importChainWith_cons_ok {P : Params} {c : Crypto} {ch : Chain} {σ σ' : State} {B : Block}
    {t : ImportTrace} (Bs : List Block) (h : importBlockWith P c ch σ B = .ok (σ', t)) :
    importChainWith P c ch σ (B :: Bs) =
      (importChainWith P c ⟨ch.ancestors ++ [B.header]⟩ σ' Bs).map (fun r => (r.1, t :: r.2)) := by
  rw [importChainWith, h]
  simp only [bind, Except.bind]
  rcases importChainWith P c ⟨ch.ancestors ++ [B.header]⟩ σ' Bs with e | ⟨σ'', ts⟩ <;> rfl

end Spec.BlockImport
