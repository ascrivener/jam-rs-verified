# Findings

Discrepancies and notable observations, newest last. Each says what was found, where, and what
was done.

## Hashes (jam-hash)

- **H1 (2026-11-29, note, no discrepancy).** jam-lean's Blake2b keeps the byte counter as a `Nat`
  and XORs `t / 2^64` into `v[13]`. The Rust passes a `u64` counter and leaves `v[13]` alone; the
  two agree because a slice has fewer than 2^64 octets (`compress_spec` takes `t : U64`, and
  `hash256_spec` covers every slice).
- **H2 (2026-11-29, Rust design).** A first draft of `block_at` tested `lo + j < |msg|`, which
  overflows (panics) for a slice within 128 octets of `usize::MAX`. It now tests `j < |msg| - lo`,
  so `hash256_spec` holds for every slice with no length hypothesis.
