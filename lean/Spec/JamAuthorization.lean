import JAM.Authorization

/-! # Characterisations of jam-lean's authorization transition (GP v0.8.1 §8)

The refinement proofs in `Refines/JamAuthorization.lean` use only the lemmas here, never
jam-lean's definitions directly. Each lemma is a paper-level statement of what the function
computes. -/

namespace Spec.Authorization

/-- $[] \ominus \{v\} = []$. -/
theorem seqMinusLeft_nil {α : Type} [BEq α] (v : α) : JAM.seqMinusLeft [] v = [] := rfl

/-- $(x \frown \mathbf{s}) \ominus \{v\}$ is $\mathbf{s}$ when $x = v$, and
    $x \frown (\mathbf{s} \ominus \{v\})$ otherwise. -/
theorem seqMinusLeft_cons {α : Type} [BEq α] (x : α) (xs : List α) (v : α) :
    JAM.seqMinusLeft (x :: xs) v = if x == v then xs else x :: JAM.seqMinusLeft xs v := rfl

/-- $F(c)$ (GP §8): the pool with the authorizer of each guarantee on core $c$ removed in turn,
    in the order of the guarantees. -/
theorem poolUsed_eq (pool : List (List UInt8)) (c : Nat) (used : List (Nat × List UInt8)) :
    JAM.poolUsed pool c used =
      used.foldl (fun p u => if u.1 = c then JAM.seqMinusLeft p u.2 else p) pool := by
  unfold JAM.poolUsed
  induction used generalizing pool with
  | nil => rfl
  | cons u us ih =>
    by_cases h : u.1 = c
    · simp [h, ih]
    · simp [h, ih]

/-- $\alpha'[c]$ (GP §8): the last $\mathsf{O}$ of $F(c)$ with the queue's entry for slot
    $\mathbf{H}_T$ (cyclic index) appended; an empty queue appends nothing. -/
theorem poolNext_eq (params : JAM.Params) (pool queue : List (List UInt8)) (c slot : Nat)
    (used : List (Nat × List UInt8)) :
    JAM.poolNext params pool queue c slot used =
      let p := JAM.poolUsed pool c used ++
        (if queue.isEmpty then [] else [queue.getD (slot % queue.length) []])
      p.drop (p.length - params.authPoolSize) := rfl

/-- $\alpha'$ (GP §8): `poolNext` for each core $c < \mathsf{C}$, reading an empty pool or queue
    past the end of the given ones. -/
theorem authorizations_eq (params : JAM.Params) (pools queues : List (List (List UInt8)))
    (slot : Nat) (used : List (Nat × List UInt8)) :
    JAM.authorizations params pools queues slot used =
      (List.range params.coreCount).map fun c =>
        JAM.poolNext params (pools.getD c []) (queues.getD c []) c slot used := rfl

end Spec.Authorization
