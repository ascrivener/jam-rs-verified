# Test vectors

Copied byte for byte from jam-lean at the pinned commit (`lean/lakefile.lean`),
`JamCryptoTest/vectors/` (see the README there for provenance and format):

* `bandersnatch_thin.txt`: the 7 Thin VRF vectors of the Bandersnatch VRF-AD specification,
  Draft 35 (davxy/bandersnatch-vrf-spec commit 181aba2), the draft GP v0.8.1 cites:
  `tag sk pk alpha ad h gamma beta proof_r proof_s`.
* `bandersnatch_pedersen.txt`: the 7 Pedersen VRF vectors of Draft 35 (same commit,
  `bandersnatch_sha-512_ell2_pedersen.json`):
  `tag sk pk alpha ad h gamma beta blinding pk_com r ok s sb`.
* `expand_message_xmd_sha512.txt`: RFC 9380 Appendix K.3 (expand_message_xmd with SHA-512,
  DST `QUUX-V01-CS02-with-expander-SHA512-256`): `msg len uniform_bytes`.
