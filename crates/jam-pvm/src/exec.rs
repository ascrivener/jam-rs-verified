//! The regular execution of one decoded instruction (GP §A.4–A.5, jam-lean's `PVM.Program.exec`),
//! and later the step function $\Psi_1$ and the run loop $\Psi$. (To be filled; owner: PVM lead.)

/// Exit reasons and the continuation marker (GP §A.1, §A.4): $\blacktriangleright$ (`Cont`), $\blacksquare$
/// (`Halt`), ☇ (`Panic`), $\infty$ (`Oog`), $\Finv \times a$ (`Fault`), $\hbar \times h$ (`Host`).
///
/// Mirrors `PVM.Status` (`Bridge.Pvm.statusOf`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// $\blacktriangleright$: continue.
    Cont,
    /// $\blacksquare$: halt.
    Halt,
    /// ☇: panic.
    Panic,
    /// $\infty$: out of gas.
    Oog,
    /// $\Finv$: page fault at an address.
    Fault(u64),
    /// $\hbar$: host call with an id.
    Host(u64),
}
