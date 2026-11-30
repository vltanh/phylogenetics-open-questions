import SplitMultiplicity.BridgeCuts
import SplitMultiplicity.Profile

/-!
# The finite decoder applied to actual graph cuts

Here `fixed` is not supplied as an assumed split-incidence formula: it is the
literal bond multiplicity of the graph after contracting all optional bridges.
The profile equation follows from the quotient-graph theorem in `BridgeCuts`.

Source-reviewed proof draft. Compilation and kernel checking have not run.
-/

namespace SplitMultiplicity.BridgeCuts.EdgeGraph

universe u v w

variable {V : Type u} {E : Type v} {X : Type w}
variable [DecidableEq E] [Fintype E] [DecidableEq (Set X)]

/-- With distinct bridge labels, a shore receives either zero or one selected
singleton cut, as determined by its membership in the actual label image. -/
theorem selectedShoreEdges_card_indicator (G : EdgeGraph V E) (C : Finset E)
    (leaf : X → V) (anchor : X) (shore : Set X)
    (hinj : ∀ a ∈ C, ∀ b ∈ C,
      G.leafComponent {a} leaf anchor = G.leafComponent {b} leaf anchor → a = b) :
    (G.selectedShoreEdges C leaf anchor shore).card =
      if shore ∈ C.image (fun e => G.leafComponent {e} leaf anchor) then 1 else 0 := by
  classical
  by_cases h : shore ∈ C.image (fun e => G.leafComponent {e} leaf anchor)
  · obtain ⟨e, he, hshore⟩ := Finset.mem_image.mp h
    rw [if_pos h, ← hshore,
      G.selectedShoreEdges_eq_singleton C leaf anchor e he hinj,
      Finset.card_singleton]
  · have hz : G.selectedShoreEdges C leaf anchor shore = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      rcases (G.mem_selectedShoreEdges C leaf anchor shore e).mp he with ⟨heC, hs⟩
      exact h (Finset.mem_image.mpr ⟨e, heC, hs⟩)
    rw [if_neg h, hz, Finset.card_empty]

/-- Partition the selected singleton cuts into contracted and retained tokens. -/
theorem selectedShoreEdges_card_partition (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X) (shore : Set X) :
    (G.selectedShoreEdges B leaf anchor shore).card =
      (G.selectedShoreEdges C leaf anchor shore).card +
      (G.selectedShoreEdges (B \ C) leaf anchor shore).card := by
  classical
  have hpart : G.selectedShoreEdges B leaf anchor shore =
      G.selectedShoreEdges C leaf anchor shore ∪
      G.selectedShoreEdges (B \ C) leaf anchor shore := by
    ext e
    simp only [mem_selectedShoreEdges, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨heB, hs⟩
      by_cases heC : e ∈ C
      · exact Or.inl ⟨heC, hs⟩
      · exact Or.inr ⟨⟨heB, heC⟩, hs⟩
    · rintro (⟨heC, hs⟩ | ⟨⟨heB, _⟩, hs⟩)
      · exact ⟨hsub heC, hs⟩
      · exact ⟨heB, hs⟩
  have hdis : Disjoint (G.selectedShoreEdges C leaf anchor shore)
      (G.selectedShoreEdges (B \ C) leaf anchor shore) := by
    apply Finset.disjoint_left.mpr
    intro e heC heR
    have hC := ((G.mem_selectedShoreEdges C leaf anchor shore e).mp heC).1
    have hR := ((G.mem_selectedShoreEdges (B \ C) leaf anchor shore e).mp heR).1
    exact (Finset.mem_sdiff.mp hR).2 hC
  rw [hpart, Finset.card_union_of_disjoint hdis]

/-- The abstract profile is exactly the actual bond multiplicity of a quotient
graph. The baseline is another actual quotient graph, not a representation
certificate or an assumed multiplicity formula. -/
theorem multiplicity_eq_profile (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hinj : ∀ a ∈ B, ∀ b ∈ B,
      G.leafComponent {a} leaf anchor = G.leafComponent {b} leaf anchor → a = b) :
    (G.contract C).multiplicity (fun x => G.quotientMap C (leaf x)) anchor =
      SplitMultiplicity.profile
        ((G.contract B).multiplicity (fun x => G.quotientMap B (leaf x)) anchor)
        ((B \ C).image (fun e => G.leafComponent {e} leaf anchor)) := by
  classical
  funext shore
  have hC := G.multiplicity_contract_add_selected C leaf anchor shore hconnected
    (fun e he => hbridges e (hsub he))
  have hB := G.multiplicity_contract_add_selected B leaf anchor shore hconnected hbridges
  have hpart := G.selectedShoreEdges_card_partition B C hsub leaf anchor shore
  have hret := G.selectedShoreEdges_card_indicator (B \ C) leaf anchor shore
    (fun a ha b hb hab =>
      hinj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab)
  unfold SplitMultiplicity.profile
  omega

/-- The finite decoder recovers exactly the labels of the bridges that remain
uncontracted in the actual graph. -/
theorem decode_actual_multiplicity (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hinj : ∀ a ∈ B, ∀ b ∈ B,
      G.leafComponent {a} leaf anchor = G.leafComponent {b} leaf anchor → a = b) :
    SplitMultiplicity.decode
        ((G.contract B).multiplicity (fun x => G.quotientMap B (leaf x)) anchor)
        (B.image (fun e => G.leafComponent {e} leaf anchor))
        ((G.contract C).multiplicity (fun x => G.quotientMap C (leaf x)) anchor) =
      (B \ C).image (fun e => G.leafComponent {e} leaf anchor) := by
  classical
  rw [G.multiplicity_eq_profile B C hsub leaf anchor hconnected hbridges hinj]
  apply SplitMultiplicity.decode_profile
  exact Finset.image_subset_image Finset.sdiff_subset

/-- Recovery of the edge tokens themselves, using their actual shore labels. -/
theorem recover_contracted_edges (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hinj : ∀ a ∈ B, ∀ b ∈ B,
      G.leafComponent {a} leaf anchor = G.leafComponent {b} leaf anchor → a = b) :
    B.filter (fun e => G.leafComponent {e} leaf anchor ∉
      SplitMultiplicity.decode
        ((G.contract B).multiplicity (fun x => G.quotientMap B (leaf x)) anchor)
        (B.image (fun e => G.leafComponent {e} leaf anchor))
        ((G.contract C).multiplicity (fun x => G.quotientMap C (leaf x)) anchor)) = C := by
  classical
  rw [G.decode_actual_multiplicity B C hsub leaf anchor hconnected hbridges hinj]
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨heB, hnot⟩
    by_contra heC
    exact hnot (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heB, heC⟩, rfl⟩)
  · intro heC
    refine ⟨hsub heC, ?_⟩
    rintro himage
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp himage
    have hfe' : f = e := hinj f (Finset.mem_sdiff.mp hf).1 e (hsub heC) hfe
    exact (Finset.mem_sdiff.mp hf).2 (hfe'.symm ▸ heC)

end SplitMultiplicity.BridgeCuts.EdgeGraph
