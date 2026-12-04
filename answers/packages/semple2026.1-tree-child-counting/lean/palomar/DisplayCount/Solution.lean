module

public import DisplayCount.Defs

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace DisplayCountChallenge

open DisplayCount

/-- Lemma 2, graph and triangle requirements of the explicit reduction. -/
theorem graft_is_binary_tree_child (G : Graph) (K : ℕ)
    (hG : G.Valid) (hK : G.Fits K) :
    let A := graftArcs G K none none
    A.RootedBinaryTreeChild (.scaffold 0) ∧ A.TriangleFree ∧
      (∀ r ∈ A.nodes, A.inDegree r = 2 → ∀ v, A.Rel r v → A.outDegree v = 0) := by
  sorry

/-- The shortcut part of Lemma 2, used to identify weakening sets. -/
theorem shortcuts_are_local (G : Graph) (K : ℕ) (hG : G.Valid) (hK : G.Fits K)
    (u v : Node) :
    (graftArcs G K none none).Shortcut u v ↔
      ∃ i ∈ Finset.range G.order, u = .spine i 0 ∧ v = .localReticulation i := by
  sorry

/-- Lemma 3, equality of the displayed trees in terms of the two kinds of choices. -/
theorem same_tree_iff (G : Graph) (K : ℕ) (hG : G.Valid) (hK : G.Fits K)
    (l₁ l₂ : Finset ℕ) (σ₁ σ₂ : Finset Connector)
    (hl₁ : l₁ ⊆ Finset.range G.order) (hl₂ : l₂ ⊆ Finset.range G.order)
    (hσ₁ : σ₁ ⊆ G.connectors K) (hσ₂ : σ₂ ⊆ G.connectors K) :
    displayedTree G K l₁ σ₁ = displayedTree G K l₂ σ₂ ↔
      σ₁ = σ₂ ∧
        ∀ v ∈ Finset.range G.order, ¬ EmptySpine G K σ₁ v → (v ∈ l₁ ↔ v ∈ l₂) := by
  sorry

/-- The product of the one- or two-choice factors in a fixed fiber. -/
theorem switching_fiber_size (G : Graph) (K : ℕ) (hG : G.Valid) (hK : G.Fits K)
    (σ : Finset Connector) (hσ : σ ⊆ G.connectors K) :
    (displayFiber G K σ).card =
      ∏ v ∈ Finset.range G.order, (if ((G.connectors K).filter fun c =>
        (if c ∈ σ then farBranch c else nearBranch c) = .spine v 0).Nonempty
        then 2 else 1) := by
  sorry

/-- Theorem 4, counting canonical displayed trees with the independence polynomial. -/
theorem independence_polynomial_identity (G : Graph) (K : ℕ)
    (hG : G.Valid) (hK : G.Fits K) :
    (displayCount G K : ℚ) =
      (2 : ℚ) ^ (G.order + (G.connectors K).card) *
        independencePolynomial G (-1 / (2 : ℚ) ^ K) := by
  sorry

/-- The reduction in Theorem 1 recovers all coefficients from one exact count. -/
theorem one_query_recovers_coefficients (G : Graph) (hG : G.Valid) :
    let K := G.order + 2
    let B : ℤ := 2 ^ K
    let Z := B ^ G.order * (displayCount G K : ℤ) / 2 ^ (G.order + (G.connectors K).card)
    decode B Z G.order = coefficients G := by
  sorry

end DisplayCountChallenge
