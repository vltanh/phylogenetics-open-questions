module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

theorem mesh_entry (a b η : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hη : 0 ≤ η) (hsmall : η ≤ 1) (hgap : a - b ≤ η / 2 * min b (1-b)) :
    a * (1 - 2 * η * (1-a)) ≤ b := by
  sorry

theorem rounded_column {E U : Type} [Fintype E] [Fintype U]
    (a b : U → E → ℝ) (η : ℝ) (hη : 0 ≤ η) (hD : 4 * η * Fintype.card E ≤ 1)
    (ha : ∀ u e, 0 ≤ a u e ∧ a u e ≤ 1)
    (hb : ∀ u e, a u e * (1 - 2 * η * (1 - a u e)) ≤ b u e)
    (hp : 0 < ∑ u, ∏ e, a u e) (h1 : (∑ u, ∏ e, a u e) ≤ 1)
    [DecidableEq E]
    (hcut : ∀ e, (∑ u, ∏ i ∈ Finset.univ.erase e, a u i) ≤ 1) :
    0 < (∑ u, ∏ e, b u e) ∧
      -Real.log (∑ u, ∏ e, b u e) ≤
        (1 + 8 * η * Fintype.card E) * -Real.log (∑ u, ∏ e, a u e) := by
  sorry

end LikelihoodMST
