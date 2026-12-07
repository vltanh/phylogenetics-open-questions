module

public import DisplayCount.Defs

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace DisplayCount

theorem display_fiber_card_of_projection (G : Graph) (K : ℕ) (σ : Finset Connector)
    (active : Finset ℕ) (hactive : active ⊆ Finset.range G.order)
    (hprojection : ∀ l₁ ⊆ Finset.range G.order, ∀ l₂ ⊆ Finset.range G.order,
      displayedTree G K l₁ σ = displayedTree G K l₂ σ ↔ l₁ ∩ active = l₂ ∩ active) :
    (displayFiber G K σ).card = 2 ^ active.card := by
  sorry

theorem display_count_of_disjoint_fibers (G : Graph) (K : ℕ)
    (hdisjoint : ∀ σ₁ ⊆ G.connectors K, ∀ σ₂ ⊆ G.connectors K, σ₁ ≠ σ₂ →
      Disjoint (displayFiber G K σ₁) (displayFiber G K σ₂)) :
    displayCount G K =
      ∑ σ ∈ (G.connectors K).powerset, (displayFiber G K σ).card := by
  sorry

theorem connector_assignments_with_forced_choices
    (C required forbidden : Finset Connector)
    (hrequired : required ⊆ C) (hforbidden : forbidden ⊆ C)
    (compatible : Disjoint required forbidden) :
    (C.powerset.filter fun σ => required ⊆ σ ∧ Disjoint forbidden σ).card =
      2^(C.card - required.card - forbidden.card) := by
  sorry

theorem sum_local_choice_products (V : Finset ℕ) (S : Finset (Finset Connector))
    (empty : Finset Connector → Finset ℕ) :
    (∑ σ ∈ S, ∏ v ∈ V, ((if v ∈ empty σ then -1 else 0) + 2 : ℚ)) =
    ∑ W ∈ V.powerset, (-1 : ℚ)^W.card * 2^(V.card-W.card) *
      ((S.filter fun σ => W ⊆ empty σ).card : ℚ) := by
  sorry

theorem sum_local_choices_as_polynomial (G : Graph) (K : ℕ) (hK : 1 ≤ K)
    (S : Finset (Finset Connector)) (q : ℕ) (empty : Finset Connector → Finset ℕ)
    (hcounts : ∀ W ⊆ Finset.range G.order, Independent G W →
      (S.filter fun σ => W ⊆ empty σ).card = 2^(q-(K-1)*W.card))
    (hconflicts : ∀ W ⊆ Finset.range G.order, ¬ Independent G W →
      (S.filter fun σ => W ⊆ empty σ).card = 0)
    (hbudget : ∀ W ∈ independentSets G, (K-1)*W.card ≤ q) :
    (∑ σ ∈ S, ∏ v ∈ Finset.range G.order, ((if v ∈ empty σ then -1 else 0)+2 : ℚ)) =
      (2 : ℚ)^(G.order+q) * independencePolynomial G (-1 / (2 : ℚ)^K) := by
  sorry

theorem independence_polynomial_identity_of_switching_counts (G : Graph) (K : ℕ)
    (hK : 1 ≤ K)
    (hprojection : ∀ σ ⊆ G.connectors K, ∀ l₁ ⊆ Finset.range G.order,
      ∀ l₂ ⊆ Finset.range G.order,
      displayedTree G K l₁ σ = displayedTree G K l₂ σ ↔
        l₁ ∩ (Finset.range G.order \ emptySpines G K σ) =
          l₂ ∩ (Finset.range G.order \ emptySpines G K σ))
    (hdisjoint : ∀ σ₁ ⊆ G.connectors K, ∀ σ₂ ⊆ G.connectors K, σ₁ ≠ σ₂ →
      Disjoint (displayFiber G K σ₁) (displayFiber G K σ₂))
    (hcounts : ∀ W ⊆ Finset.range G.order, Independent G W →
      ((G.connectors K).powerset.filter fun σ => W ⊆ emptySpines G K σ).card =
        2^((G.connectors K).card-(K-1)*W.card))
    (hconflicts : ∀ W ⊆ Finset.range G.order, ¬ Independent G W →
      ((G.connectors K).powerset.filter fun σ => W ⊆ emptySpines G K σ).card = 0)
    (hbudget : ∀ W ∈ independentSets G, (K-1)*W.card ≤ (G.connectors K).card) :
    (displayCount G K : ℚ) = (2 : ℚ)^(G.order+(G.connectors K).card) *
      independencePolynomial G (-1 / (2 : ℚ)^K) := by
  sorry

theorem decode_signed_expansion (half : ℤ) (a : ℕ → ℤ) (n : ℕ)
    (positive : 0 < half) (bounded : ∀ j ≤ n, 0 ≤ a j ∧ a j < half) :
    decode (2*half) (signedEncode (2*half) a n) n = (List.range (n+1)).map a := by
  sorry

theorem decode_graph_coefficients_of_expansion (G : Graph) (Z : ℤ)
    (hsigned : Z = signedEncode (2^(G.order+2))
      (fun j => ((independentSets G).filter fun W => W.card = j).card) G.order) :
    decode (2^(G.order+2)) Z G.order = coefficients G := by
  sorry

theorem recover_coefficients_of_display_count_identity (G : Graph)
    (hcount :
      (displayCount G (G.order+2) : ℚ) =
        (2 : ℚ)^(G.order+(G.connectors (G.order+2)).card) *
          independencePolynomial G (-1/(2 : ℚ)^(G.order+2))) :
    let K := G.order+2
    let B : ℤ := 2^K
    let Z := B^G.order * (displayCount G K : ℤ) / 2^(G.order+(G.connectors K).card)
    decode B Z G.order = coefficients G := by
  sorry

end DisplayCount
