module

import LikelihoodRefinement.Defs

namespace LikelihoodRefinement

noncomputable section

theorem uniform_padding_bounds {X : Type} {r l : ℕ} (hr : 2 ≤ r) (hl : 0 < l)
    (T : Tree X) (hT : complete T) (data : Alignment X r l) (obs : allObservedSomewhere data)
    (D : ℕ) (hD : 10 ≤ D) :
    let s := parsimony (by omega : 0 < r) T data
    let N := (scaleBase r (edges T) l) ^ D
    let denominator := Real.log ((N + l : ℕ) : ℝ)
    (1 - paddingDeficit D) * s ≤ profileCost (by omega : 0 < r) T data N / denominator ∧
      profileCost (by omega : 0 < r) T data N / denominator ≤ (1 + 5 / (D : ℝ)) * s := by
  sorry

theorem encoded_padding_preserves_strict_order {X : Type} {r l : ℕ}
    (hr : 2 ≤ r) (hl : 0 < l) (T U : Tree X) (hT : complete T) (hU : complete U)
    (hE : edges T = edges U) (data : Alignment X r l) (obs : allObservedSomewhere data)
    (comparison : parsimony (by omega : 0 < r) T data < parsimony (by omega : 0 < r) U data) :
    let padding := (scaleBase r (edges T) l) ^ paddingExponent (edges T * l)
    profileCost (by omega : 0 < r) T data padding < profileCost (by omega : 0 < r) U data padding := by
  sorry

end
end LikelihoodRefinement
