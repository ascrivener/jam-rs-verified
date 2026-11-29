# jam-authorization: the authorizer pools (GP v0.8.1 §8)

| Rust (`crates/jam-authorization`) | jam-lean (`JAM/Authorization.lean`) | Theorem (`lean/Refines/JamAuthorization.lean`) |
|---|---|---|
| `hash_eq` | equality of the hashes' octets | `Refines.JamAuthorization.hash_eq_spec` |
| `seq_minus_left` | `JAM.seqMinusLeft` ($\mathbf{s} \ominus \{v\}$, GP §3) | `Refines.JamAuthorization.seq_minus_left_spec` |
| `pool_used` | `JAM.poolUsed` ($F(c)$) | `Refines.JamAuthorization.pool_used_spec` |
| `keep_last` | the last $n$ of $p \frown [\mathit{next}]$ (a helper, no jam-lean counterpart) | `Refines.JamAuthorization.keep_last_spec` |
| `pool_next` | `JAM.poolNext` ($\alpha'[c]$) | `Refines.JamAuthorization.pool_next_spec` |
| `authorizations` | `JAM.authorizations` ($\alpha \mapsto \alpha'$) | `Refines.JamAuthorization.authorizations_spec` |

**What is proved.** Each function returns without panicking and equals its jam-lean definition on
the bridged inputs. `authorizations_spec` has two hypotheses: `params.coreCount = core_count` and
`params.authPoolSize = pool_size`. The Rust takes $\mathsf{C}$ and $\mathsf{O}$ as plain arguments,
and these hypotheses connect them to jam-lean's parameter record. They are satisfiable:
`authorizations_tiny` applies the theorem at `JAM.Params.tiny` with `core_count = 2` and
`pool_size = 8`. `pool_next_spec` has the second hypothesis only. The other theorems have none.

There are no size hypotheses. The Rust never forms $|F(c)| + 1$: `keep_last` computes how many
elements of $F(c)$ to keep from $\mathsf{O} - 1$ (when the queue adds an entry), so no arithmetic
can overflow.

**Bridges** (`lean/Bridge/JamAuthorization.lean`), each a map through `Bridge.hashList` with
nothing computed:
- `Bridge.hashes`: a hash sequence becomes jam-lean's `List (List UInt8)` (`hashes_injective`).
- `Bridge.pools`: a sequence of pools or queues becomes `List (List (List UInt8))`
  (`pools_injective`).
- `Bridge.usedAuth`: a guarantee's `(core, authorizer)` becomes `(Nat, List UInt8)`
  (`usedAuth_injective`).

**What is not proved.** jam-lean's pools and queues may hold octet sequences of any length. The
theorem covers those whose entries are 32-octet hashes, i.e. the image of the bridge, which is
every value the state can hold. jam-lean does not require the GP bounds ($|\alpha[c]| \le
\mathsf{O}$, $|\phi[c]| = \mathsf{Q}$, at most one guarantee per core), and neither does the Rust.
Both behave the same way without them. The core index of a guarantee is a `u16`, as in the codec's
`WorkReport`.

**Behaviour kept from jam-lean.** A core past the end of the given pools or queues reads an empty
one (`getD c []`). The queue index $\mathbf{H}_T$ is reduced mod the queue's length, and an empty
queue adds nothing. Each guarantee on the core removes its authorizer's left-most occurrence, in
the guarantees' order.

**Tests.** The crate's unit tests compare `authorizations` against a direct transcription of the
paper on random inputs. The differential test (`auth`, `auth_keep` tags) runs the compiled Rust
against the generated Lean, including `pool_size` near `usize::MAX`, `slot` near `u32::MAX` and
guarantees on cores outside the range. The transition has no rejection paths.
