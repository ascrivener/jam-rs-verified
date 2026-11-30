//! Accumulation's work types (GP v0.8.1 §12, Appendix C) as jam-lean's `JAM/Work.lean` and
//! `JAM/Params.lean` define them, written in the subset of Rust that Aeneas translates. The
//! encoders are proved equal to jam-lean's in `lean/Refines/JamWork.lean`.
//!
//! The work-report types themselves (`WorkReport`, `WorkDigest`, `WorkResult`, …) are jam-codec's;
//! this crate holds only what jam-codec lacks: the chain parameters, the operand tuple, the deferred
//! transfer, the accumulation input and one service's accumulation statistics.
//!
//! Style: no `unsafe`, plain `while` loops, no iterator chains, output appended to a `&mut Vec<u8>`.

use jam_codec::{encode_fixed, encode_hash, encode_nat, encode_var, Encode, Hash, WorkResult};

/// The chain parameters that `fetch` case 0 encodes, in its order (GP v0.8.1 Appendix B, $\Omega_Y$;
/// jam-lean's `JAM.Params`). Gas and deposit values are `u64`, the rest `u32`.
pub struct Params {
    /// $\mathsf{B}_I$
    pub item_deposit: u64,
    /// $\mathsf{B}_L$
    pub byte_deposit: u64,
    /// $\mathsf{B}_S$
    pub base_deposit: u64,
    /// $\mathsf{C}$
    pub core_count: u32,
    /// $\mathsf{D}$
    pub expunge_period: u32,
    /// $\mathsf{E}$
    pub epoch_len: u32,
    /// $\mathsf{G}_A$
    pub report_acc_gas: u64,
    /// $\mathsf{G}_I$
    pub package_auth_gas: u64,
    /// $\mathsf{G}_R$
    pub package_ref_gas: u64,
    /// $\mathsf{G}_T$
    pub block_acc_gas: u64,
    /// $\mathsf{H}$
    pub recent_history_len: u32,
    /// $\mathsf{I}$
    pub max_package_items: u32,
    /// $\mathsf{J}$
    pub max_report_deps: u32,
    /// $\mathsf{K}$
    pub max_block_tickets: u32,
    /// $\mathsf{L}$
    pub max_lookup_anchor_age: u32,
    /// $\mathsf{O}$
    pub auth_pool_size: u32,
    /// $\mathsf{P}$
    pub slot_seconds: u32,
    /// $\mathsf{Q}$
    pub auth_queue_size: u32,
    /// $\mathsf{R}$
    pub rotation_period: u32,
    /// $\mathsf{T}$
    pub max_package_xts: u32,
    /// $\mathsf{U}$
    pub assurance_timeout: u32,
    /// $\mathsf{W}_A$
    pub max_auth_code_size: u32,
    /// $\mathsf{W}_I$
    pub max_input_size: u32,
    /// $\mathsf{W}_C$
    pub max_service_code_size: u32,
    /// $\mathsf{W}_M$
    pub max_package_imports: u32,
    /// $\mathsf{W}_R$
    pub max_report_var_size: u32,
    /// $\mathsf{W}_T$
    pub memo_size: u32,
    /// $\mathsf{W}_X$
    pub max_package_exports: u32,
    /// $\mathsf{Y}$
    pub epoch_tail_start: u32,
}

impl Params {
    /// $\mathcal{E}$ of the parameters as `fetch` case 0 returns them.
    ///
    /// Refines `JAM.Params.encode`.
    pub fn encode(&self, out: &mut Vec<u8>) {
        self.encode_deposits(out);
        self.encode_gas(out);
        self.encode_limits(out);
        self.encode_sizes(out);
    }

    /// $\mathcal{E}_8(\mathsf{B}_I, \mathsf{B}_L, \mathsf{B}_S) \frown \mathcal{E}_2(\mathsf{C}) \frown \mathcal{E}_4(\mathsf{D}, \mathsf{E})$.
    fn encode_deposits(&self, out: &mut Vec<u8>) {
        encode_fixed(8, self.item_deposit, out);
        encode_fixed(8, self.byte_deposit, out);
        encode_fixed(8, self.base_deposit, out);
        encode_fixed(2, self.core_count as u64, out);
        encode_fixed(4, self.expunge_period as u64, out);
        encode_fixed(4, self.epoch_len as u64, out);
    }

    /// $\mathcal{E}_8(\mathsf{G}_A, \mathsf{G}_I, \mathsf{G}_R, \mathsf{G}_T)$.
    fn encode_gas(&self, out: &mut Vec<u8>) {
        encode_fixed(8, self.report_acc_gas, out);
        encode_fixed(8, self.package_auth_gas, out);
        encode_fixed(8, self.package_ref_gas, out);
        encode_fixed(8, self.block_acc_gas, out);
    }

    /// $\mathcal{E}_2(\mathsf{H}, \mathsf{I}, \mathsf{J}, \mathsf{K}) \frown \mathcal{E}_4(\mathsf{L}) \frown
    /// \mathcal{E}_2(\mathsf{O}, \mathsf{P}, \mathsf{Q}, \mathsf{R}, \mathsf{T}, \mathsf{U})$.
    fn encode_limits(&self, out: &mut Vec<u8>) {
        encode_fixed(2, self.recent_history_len as u64, out);
        encode_fixed(2, self.max_package_items as u64, out);
        encode_fixed(2, self.max_report_deps as u64, out);
        encode_fixed(2, self.max_block_tickets as u64, out);
        encode_fixed(4, self.max_lookup_anchor_age as u64, out);
        encode_fixed(2, self.auth_pool_size as u64, out);
        encode_fixed(2, self.slot_seconds as u64, out);
        encode_fixed(2, self.auth_queue_size as u64, out);
        encode_fixed(2, self.rotation_period as u64, out);
        encode_fixed(2, self.max_package_xts as u64, out);
        encode_fixed(2, self.assurance_timeout as u64, out);
    }

    /// $\mathcal{E}_4(\mathsf{W}_A, \mathsf{W}_I, \mathsf{W}_C, \mathsf{W}_M, \mathsf{W}_R, \mathsf{W}_T, \mathsf{W}_X, \mathsf{Y})$.
    fn encode_sizes(&self, out: &mut Vec<u8>) {
        encode_fixed(4, self.max_auth_code_size as u64, out);
        encode_fixed(4, self.max_input_size as u64, out);
        encode_fixed(4, self.max_service_code_size as u64, out);
        encode_fixed(4, self.max_package_imports as u64, out);
        encode_fixed(4, self.max_report_var_size as u64, out);
        encode_fixed(4, self.memo_size as u64, out);
        encode_fixed(4, self.max_package_exports as u64, out);
        encode_fixed(4, self.epoch_tail_start as u64, out);
    }
}

/// An operand tuple $\mathbb{U}$, the accumulation input from one work item (GP eq. `operandtuple`).
pub struct OperandTuple {
    /// $p$, the work-package hash.
    pub package_hash: Hash,
    /// $e$, the segment root.
    pub segment_root: Hash,
    /// $a$, the authorizer hash.
    pub authorizer: Hash,
    /// $y$, the payload hash.
    pub payload_hash: Hash,
    /// $g$, the accumulate gas limit.
    pub gas_limit: u64,
    /// $\mathbf{t}$, the authorizer trace.
    pub auth_trace: Vec<u8>,
    /// $\mathbf{l}$, the work result.
    pub result: WorkResult,
}

impl Encode for OperandTuple {
    /// $\mathcal{E}(0, p, e, a, y, g, O(\mathbf{l}), \updownarrow \mathbf{t})$ (GP Appendix C).
    ///
    /// Refines `JAM.OperandTuple.encode`.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_nat(0, out);
        encode_hash(&self.package_hash, out);
        encode_hash(&self.segment_root, out);
        encode_hash(&self.authorizer, out);
        encode_hash(&self.payload_hash, out);
        encode_nat(self.gas_limit, out);
        self.result.encode(out);
        encode_var(&self.auth_trace, out);
    }
}

/// A deferred transfer (GP v0.8.1 eq. `defxfer`).
pub struct DeferredTransfer {
    /// $s$, the source service.
    pub source: u32,
    /// $d$, the destination service.
    pub dest: u32,
    /// Whether the destination's supervisor balance is credited rather than its balance.
    pub dest_supervisor: bool,
    /// $a$, the amount.
    pub amount: u64,
    /// $m$, the $\mathsf{W}_T$-octet memo.
    pub memo: Vec<u8>,
    /// $g$, the gas limit.
    pub gas: u64,
}

/// Cloning a transfer clones its memo (`checkpoint`'s $y' \equiv x$ copies the transfers).
impl Clone for DeferredTransfer {
    fn clone(&self) -> DeferredTransfer {
        DeferredTransfer {
            source: self.source,
            dest: self.dest,
            dest_supervisor: self.dest_supervisor,
            amount: self.amount,
            memo: self.memo.clone(),
            gas: self.gas,
        }
    }
}

impl Encode for DeferredTransfer {
    /// $\mathcal{E}(1, \mathcal{E}_4(s), \mathcal{E}_4(d), x_u, \mathcal{E}_8(a), m, \mathcal{E}_8(g))$ (GP v0.8.1 Appendix C).
    ///
    /// Refines `JAM.DeferredTransfer.encode`.
    fn encode(&self, out: &mut Vec<u8>) {
        encode_nat(1, out);
        encode_fixed(4, self.source as u64, out);
        encode_fixed(4, self.dest as u64, out);
        let u: u64 = if self.dest_supervisor { 1 } else { 0 };
        encode_nat(u, out);
        encode_fixed(8, self.amount, out);
        out.extend_from_slice(&self.memo);
        encode_fixed(8, self.gas, out);
    }
}

/// An accumulation input: an operand tuple or a deferred transfer (GP §12).
pub enum AccumulateInput {
    Operand(OperandTuple),
    Transfer(DeferredTransfer),
}

impl Encode for AccumulateInput {
    /// $\mathcal{E}$ of an accumulation input.
    ///
    /// Refines `JAM.AccumulateInput.encode`.
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            AccumulateInput::Operand(o) => o.encode(out),
            AccumulateInput::Transfer(x) => x.encode(out),
        }
    }
}

/// One service's accumulation statistics $(s, (N, T, G))$: work items accumulated, transfers
/// received, gas used (jam-lean's `Nat × AccStat`, `JAM/Accumulation.lean`).
pub struct AccStat {
    /// $s$, the service.
    pub service: u32,
    /// $N$, the number of work digests accumulated.
    pub count: u32,
    /// $T$, the number of deferred transfers received.
    pub transfers: u32,
    /// $G$, the gas used.
    pub gas: u64,
}

#[cfg(test)]
mod tests;
