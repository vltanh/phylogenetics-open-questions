import SplitMultiplicity.LeafSeparation

/-!
# Structural hypotheses imply support preservation and exact decoding

The assumptions are literal degrees, induced edge counts, bridge deletions,
and the local endpoint/walk data of `CyclePort`. Neither split-label
injectivity nor split redundancy is assumed.

Kernel-checked proof library; see docs/SCOPE.md for the formal boundaries.
-/

namespace SplitMultiplicity.BridgeCuts.EdgeGraph

universe u v w

variable {V : Type u} {E : Type v} {X : Type w}
variable [DecidableEq E] [Fintype V] [Fintype E]

/-- Checkable local graph data for a bridge incident with an unlabelled port. -/
def HasUnlabelledCyclePort (G : EdgeGraph V E) (leaf : X → V) (e : E) : Prop :=
  ∃ (port outer first second : V) (a b : E),
    G.CyclePort port outer first second e a b ∧ ∀ x, leaf x ≠ port

/-- Actual bond multiplicities after vertex contraction, with labels mapped
to the actual quotient vertices. -/
noncomputable def contractionMultiplicity (G : EdgeGraph V E) (leaf : X → V)
    (anchor : X) (C : Finset E) : Set X → ℕ :=
  (G.contract C).multiplicity (fun x => G.quotientMap C (leaf x)) anchor

/-- The existing finite decoder, applied to actual graph data and then pulled
back along the actual singleton-cut shore labels. -/
noncomputable def decodeContractions (G : EdgeGraph V E) (B : Finset E)
    (leaf : X → V) (anchor : X) (m : Set X → ℕ) : Finset E := by
  classical
  exact B.filter (fun e => G.leafComponent {e} leaf anchor ∉
    SplitMultiplicity.decode (G.contractionMultiplicity leaf anchor B)
      (B.image (fun e => G.leafComponent {e} leaf anchor)) m)

/-- Concrete local cycle data force redundancy of an actual bridge split. -/
theorem port_redundancy (G : EdgeGraph V E) (leaf : X → V) (anchor : X) (e : E)
    (hconnected : G.ConnectedAfter ∅) (hbridge : G.IsCut {e})
    (hport : G.HasUnlabelledCyclePort leaf e) :
    2 ≤ G.multiplicity leaf anchor (G.leafComponent {e} leaf anchor) := by
  obtain ⟨port, outer, first, second, a, b, hp, hleaf⟩ := hport
  exact hp.multiplicity_ge_two leaf anchor hleaf hconnected hbridge

/-- Every selected subset preserves the actual positive split support, from
structural graph hypotheses alone. -/
theorem structural_support_preserved (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse)
    (hports : ∀ e ∈ B, G.HasUnlabelledCyclePort leaf e) :
    ∀ shore : Set X, 0 < G.contractionMultiplicity leaf anchor C shore ↔
      0 < G.multiplicity leaf anchor shore := by
  have hinj : ∀ a ∈ C, ∀ b ∈ C,
      G.leafComponent {a} leaf anchor = G.leafComponent {b} leaf anchor → a = b := by
    intro a ha b hb hab
    exact G.bridge_leafComponent_injective leaf anchor hconnected hdegree hsparse
      (hbridges a (hsub ha)) (hbridges b (hsub hb)) hab
  apply (G.support_preserved_iff_redundant_bridges C leaf anchor hconnected
    (fun e he => hbridges e (hsub he)) hinj).mpr
  intro e he
  exact G.port_redundancy leaf anchor e hconnected (hbridges e (hsub he))
    (hports e (hsub he))

/-- Exact recovery needs the structural split-separation condition; the port
condition is used only for support preservation, not for this stronger inverse. -/
theorem structural_decoder (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse) :
    G.decodeContractions B leaf anchor (G.contractionMultiplicity leaf anchor C) = C := by
  classical
  have recovered := G.recover_contracted_edges_of_sparse B C hsub leaf anchor
    hconnected hbridges hdegree hsparse
  unfold decodeContractions
  dsimp only [contractionMultiplicity]
  exact recovered

/-- Distinct contraction subsets have distinct actual multiplicity functions.
Injectivity follows from the graph decoder; it is not a representation input. -/
theorem structural_contraction_injective (G : EdgeGraph V E) (B : Finset E)
    (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse) :
    Set.InjOn (G.contractionMultiplicity leaf anchor) {C : Finset E | C ⊆ B} := by
  intro C hC D hD hCD
  have h := congrArg (G.decodeContractions B leaf anchor) hCD
  rw [G.structural_decoder B C hC leaf anchor hconnected hbridges hdegree hsparse,
    G.structural_decoder B D hD leaf anchor hconnected hbridges hdegree hsparse] at h
  exact h

/-- Combined structural conclusion for every chosen subset. All assumptions
are graph incidence, graph reachability, labels, degrees, and edge counts. -/
theorem structural_support_and_recovery (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse)
    (hports : ∀ e ∈ B, G.HasUnlabelledCyclePort leaf e) :
    (∀ shore : Set X, 0 < G.contractionMultiplicity leaf anchor C shore ↔
      0 < G.multiplicity leaf anchor shore) ∧
    G.decodeContractions B leaf anchor (G.contractionMultiplicity leaf anchor C) = C := by
  exact ⟨G.structural_support_preserved B C hsub leaf anchor hconnected hbridges
      hdegree hsparse hports,
    G.structural_decoder B C hsub leaf anchor hconnected hbridges hdegree hsparse⟩

end SplitMultiplicity.BridgeCuts.EdgeGraph
