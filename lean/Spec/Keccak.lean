import JAM.Keccak

/-! # Characterisations of jam-lean's Keccak-256 ($\mathcal{H}_K$, GP §3.8)

Only what the refinement theorems need about $\mathcal{H}_K$: its output length. The hash itself
stays a parameter of the Rust code (CLAUDE.md, "Crypto stays a parameter"). -/

namespace Spec.Keccak

/-- $\mathcal{H}_K$ = Keccak-256 outputs 32 octets, on every input. -/
theorem keccak256_size (m : ByteArray) : (JAM.Keccak.keccak256 m).size = 32 := by
  simp [JAM.Keccak.keccak256, JAM.Keccak.sponge256, ByteArray.size]

end Spec.Keccak
