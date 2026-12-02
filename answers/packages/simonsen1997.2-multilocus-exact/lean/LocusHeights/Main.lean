import LocusHeights.Polynomials

open scoped BigOperators

namespace LocusHeightsChallenge

theorem projection_change_rates {m : ℕ} (rates : Rates m) (keep : LocusSet m)
    (start target : State m) (hTarget : projected keep target = target)
    (hDifferent : target ≠ projected keep start) :
    changeRate rates start (projected keep) target =
      changeRate rates (projected keep start) id target := by
  sorry

theorem terminal_rate_from_rows {m k : ℕ} (rates : Rates m)
    (states : Fin k → State m) (hInjective : Function.Injective states)
    (hNonempty : ∀ i, states i ≠ 0)
    (hClosed : ∀ i, ∀ e ∈ eventList rates (states i), e.2 ≠ 0 →
      compact e.1 = 0 ∨ ∃ j, compact e.1 = states j) :
    terminalRate rates states =
      (negativeMatrix rates states).mulVec (fun _ => 1) := by
  sorry

theorem pair_diagonal_formula (r : ℝ) (hr : 0 ≤ r) :
    pairDiagonal r = (r + 9) / (2 * r^2 + 13 * r + 9) := by
  sorry

theorem triple_diagonal_formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tripleDiagonal a b =
      evalSparse jointNumerator a b / evalSparse jointDenominator a b := by
  sorry

theorem spatial_diagonal_formula (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spatialDiagonal a b =
      evalSparse spatialNumerator a b / evalSparse spatialDenominator a b := by
  sorry

theorem strict_diagonal_deficit (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    spatialDiagonal a b ≤ tripleDiagonal a b ∧
      (spatialDiagonal a b = tripleDiagonal a b ↔ a * b = 0) := by
  sorry

theorem triple_product_moment_formula (r : ℝ) (hr : 0 ≤ r) :
    tripleMoment r =
      horner tripleMomentNumerator r / horner tripleMomentDenominator r := by
  sorry

theorem three_sample_height_covariance_formula (r : ℝ) (hr : 0 ≤ r) :
    threeSampleHeightCovariance r =
      horner threeSampleCovarianceNumerator r / horner threeSampleCovarianceDenominator r := by
  sorry

end LocusHeightsChallenge
