module

public import WeightedPolytomy.Defs

public section

set_option autoImplicit false

namespace WeightedPolytomy

variable {S : Type} [DecidableEq S]

theorem separation_spans (g : GeneVertex S) {left right : Finset S}
    (h : separates g left right) : crosses g left right := by
  sorry

theorem split_speciation_flags (g : GeneVertex S) {left right : Finset S}
    (disjoint : Disjoint left right) (h : separates g left right) :
    edgeHits g left + edgeHits g right = 2 := by
  sorry

theorem loss_offset_nonnegative (genes : List (GeneVertex S)) {left right : Finset S}
    (disjoint : Disjoint left right) :
    2 * nSpec genes left right ≤ nHits genes left + nHits genes right := by
  sorry

theorem loss_conservation (genes : List (GeneVertex S)) {left right : Finset S}
    (disjoint : Disjoint left right) :
    nLoss genes left right + 2 * nSpec genes left right =
      nHits genes left + nHits genes right := by
  sorry

theorem add_costs (d₁ l₁ d₂ l₂ : ℕ) :
    costMonomial d₁ l₁ * costMonomial d₂ l₂ =
      costMonomial (d₁ + d₂) (l₁ + l₂) := by
  sorry

theorem four_lineage_probabilities :
    kingman 4 2 * kingman 2 1 * kingman 2 1 = 1 / 9 ∧
    kingman 4 1 * kingman 3 1 * kingman 2 1 = 1 / 18 := by
  sorry

theorem local_measure_mass (terms : List (ℚ × ℕ × ℕ)) :
    Polynomial.eval 1 (Polynomial.eval 1 (localMeasure terms)) =
      (terms.map fun entry => entry.1).sum := by
  sorry

end WeightedPolytomy
