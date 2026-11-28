import JAM.Blake2b

/-! # Characterisations of jam-lean's Blake2b (GP §3.8)

Only what the refinement theorems need about $\mathcal{H}$: its output length. The hash itself
stays a parameter of the Rust code (CLAUDE.md, "Crypto stays a parameter"). -/

namespace Spec.Blake2b

/-- $\mathcal{H}$ = Blake2b-256 outputs 32 octets, on every input. -/
theorem hash256_size (m : ByteArray) : (JAM.Blake2b.hash256 m).size = 32 := by
  simp [JAM.Blake2b.hash256, JAM.Blake2b.hash, ByteArray.size]

end Spec.Blake2b
