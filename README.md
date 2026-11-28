# jam-rs-verified

Provably correct Rust components of a JAM node, proved equal to the Lean model
[jam-lean](https://github.com/ascrivener/jam-lean) (Gray Paper v0.8.1).

The Rust code is written in a provable style. [Aeneas](https://github.com/AeneasVerif/aeneas)
(with Charon) translates it into pure Lean functions, and Lean theorems prove those functions equal
to jam-lean's definitions. The long-term target is jam-lean's state-transition function, with
cryptography kept as a parameter.

**Status:** just started. The first milestone is the codec (Gray Paper Appendix C).

**What is proved and what is trusted.** Theorems relate the Aeneas translation of the Rust source
to jam-lean. The Rust compiler (rustc/LLVM), Charon's reading of Rust, Aeneas's translation and
Aeneas's models of the Rust standard library are trusted, not proved.

Licensed under the [Apache License 2.0](LICENSE).
