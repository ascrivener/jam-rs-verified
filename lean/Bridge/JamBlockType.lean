import Generated.JamBlock.Funs
import Bridge.JamCodec
import Bridge.JamAccount
import JAM.Block

/-! # The block $B = (\mathbf{H}, \mathbf{E})$: `Bridge.Block.blockOf`

The Rust `jam_block::import::Block` as jam-lean's `JAM.Block`, field by field. Each field goes
through jam-codec's bridge for its element type, and nothing is computed. `blockOf_injective`
holds on blocks whose guaranteed reports carry `ReportSorted` (jam-codec's order invariants, which
its decoder establishes). Once jam-codec's `Block` lands (#175), this moves over to it unchanged. -/

open Aeneas Aeneas.Std Result

namespace Bridge.Block

open Bridge jam_block.import

/-- A preimage $(s, \mathbf{d})$ of $\mathbf{E}_P$ as jam-lean's. -/
def preimageOf (p : jam_codec.Preimage) : JAM.Preimage where
  requester := p.requester.val
  blob := vblob p.blob

/-- $\mathbf{E}$, field by field. -/
def extrinsicOf (x : Extrinsic) : JAM.Extrinsic where
  tickets := x.tickets.val.map ticketProof
  disputes := disputes x.disputes
  preimages := x.preimages.val.map preimageOf
  assurances := x.assurances.val.map assurance
  guarantees := x.guarantees.val.map guarantee

/-- $B$, field by field. -/
def blockOf (b : Block) : JAM.Block where
  header := header b.header
  extrinsic := extrinsicOf b.extrinsic

theorem preimageOf_injective : Function.Injective preimageOf := by
  rintro ⟨r1, b1⟩ ⟨r2, b2⟩ h
  simp only [preimageOf, JAM.Preimage.mk.injEq] at h
  rw [scalar_val_injective h.1, vblob_injective h.2]

/-- Every guaranteed report of `b` carries jam-codec's order invariants. -/
def BlockSorted (b : Block) : Prop := ∀ g ∈ b.extrinsic.guarantees.val, ReportSorted g.report

theorem blockOf_injective {a b : Block} (ha : BlockSorted a) (hb : BlockSorted b)
    (h : blockOf a = blockOf b) : a = b := by
  obtain ⟨ha1, ⟨t1, p1, g1, a1, d1⟩⟩ := a
  obtain ⟨hb1, ⟨t2, p2, g2, a2, d2⟩⟩ := b
  simp only [BlockSorted] at ha hb
  simp only [blockOf, extrinsicOf, JAM.Block.mk.injEq, JAM.Extrinsic.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
  have L {α β : Type} {f : α → β} (hf : Function.Injective f) {u v : alloc.vec.Vec α}
      (h : u.val.map f = v.val.map f) : u = v :=
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr hf h)
  rw [header_injective e1, L ticketProof_injective e2, disputes_injective e3,
    L preimageOf_injective e4, L assurance_injective e5,
    alloc.vec.Vec.ext _ _ (Bridge.Account.map_injective_on (fun g => ReportSorted g.report)
      (fun x y hx hy => guarantee_injective_of_sorted hx hy) _ _ ha hb e6)]

end Bridge.Block
