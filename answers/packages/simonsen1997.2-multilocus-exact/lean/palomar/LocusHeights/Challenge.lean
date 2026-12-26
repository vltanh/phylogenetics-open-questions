module

public import LocusHeights.Models

@[expose] public section

set_option autoImplicit false

namespace LocusHeights

open scoped BigOperators

theorem pair_diagonal_formula (r : ℝ) (hr : 0 ≤ r) :
    pairDiagonal r = (r + 9) / (2 * r^2 + 13 * r + 9) := by
  sorry

theorem triple_diagonal_formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tripleDiagonal a b = (jointNumerators 0).eval a b / jointDenominator.eval a b := by
  sorry

theorem spatial_diagonal_formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spatialDiagonal a b = (spatialNumerators 0).eval a b / spatialDenominator.eval a b := by
  sorry

theorem strict_diagonal_deficit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spatialDiagonal a b ≤ tripleDiagonal a b ∧
      (spatialDiagonal a b = tripleDiagonal a b ↔ a * b = 0) := by
  sorry

end LocusHeights
