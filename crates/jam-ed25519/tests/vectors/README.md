# Ed25519 test vectors

`ed25519.txt` is jam-lean's `JamCryptoTest/vectors/ed25519.txt` at the pinned jam-lean commit
(`lean/lake-manifest.json`), copied byte for byte. Format (one case per line):
`tag zip215 rfc8032Strict rfc8032Cofactorless key msg sig`, octet strings in hex, `-` for empty.
`tests/verify.rs` checks the `zip215` column, the rules jam-lean's closed model `JAM.crypto` fixes.
See jam-lean's `JamCryptoTest/vectors/README.md` for where each group of cases comes from.
