module

public import LikelihoodMST.Grid

@[expose] public noncomputable section

namespace LikelihoodMST

theorem fill_deficits {A : Type} [Fintype A] (L : A → A → ℝ)
    (hn : ∀ a b, 0 ≤ L a b) (hr : ∀ a, ∑ b, L a b ≤ 1) (hc : ∀ b, ∑ a, L a b ≤ 1) :
    (∀ a b, L a b ≤ completeRows L a b) ∧
    (∀ a, Law (completeRows L a)) ∧ (∀ b, ∑ a, completeRows L a b = 1) := by
  sorry

theorem fit_component {E U J : Type} [Fintype E] [Fintype U] [Fintype J] [DecidableEq E]
    (a s b : J → U → E → ℝ) (δ η ξ m : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hm : 0 < m)
    (hD : 16 * η * Fintype.card E ≤ ξ)
    (hK : 16 * δ * Fintype.card J * Fintype.card E ≤ ξ/m)
    (ha : ∀ j u e, 0 ≤ a j u e)
    (hφ : ∀ j, 0 < (∑ u, ∏ e, a j u e) ∧ (∑ u, ∏ e, a j u e) ≤ 1)
    (hs : ∀ j u e, (1-δ) * a j u e ≤ s j u e ∧ s j u e ≤ 1)
    (h1 : ∀ j, (∑ u, ∏ e, s j u e) ≤ 1)
    (hb : ∀ j u e, ∃ z, 0 ≤ z ∧ z ≤ s j u e ∧ s j u e - z ≤ η / 2 * min z (1-z) ∧ z ≤ b j u e)
    (hcut : ∀ j e, (∑ u, ∏ i ∈ Finset.univ.erase e, s j u i) ≤ 1) :
    (∀ j, 0 < (∑ u, ∏ e, b j u e)) ∧
    (∑ j, -Real.log (∑ u, ∏ e, b j u e)) ≤
      (1+ξ) * (∑ j, -Real.log (∑ u, ∏ e, a j u e)) + ξ/(4*m) := by
  sorry

end LikelihoodMST
