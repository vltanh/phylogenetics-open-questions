import OperatorFlow.Challenge

noncomputable section
open scoped Classical


open MeasureTheory
open scoped BigOperators

namespace OperatorFlowSolution

open OperatorFlow

theorem coefficient_moments {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (e f : TaxonPair n) :
    (∫ s : Mask n × DistanceVector n, coefficient α s.1 s.2 e ∂((maskLaw n).prod (noiseLaw n))) = 0 ∧
    (∫ s : Mask n × DistanceVector n, coefficient α s.1 s.2 e * coefficient α s.1 s.2 f
      ∂((maskLaw n).prod (noiseLaw n))) = coeffMoment α e f := by
  sorry

theorem neutral_moments {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (μ : Measure (DistanceVector n))
    [IsProbabilityMeasure μ] (hμ : finiteSecond μ) :
    finiteSecond (crossLaw α μ) ∧
    (∀ e, mean (crossLaw α μ) e = mean μ e) ∧
    (∀ e f, cov (crossLaw α μ) e f = (1 + coeffMoment α e f) / 2 * cov μ e f) := by
  sorry

theorem stationary_iff_point {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (hcrit : width α ^ 2 ≠ 3)
    (μ : Measure (DistanceVector n)) [IsProbabilityMeasure μ] (hμ : finiteSecond μ) :
    crossLaw α μ = μ ↔ ∃ d : DistanceVector n, μ = Measure.dirac d := by
  sorry

theorem independent_sweep {n m : ℕ} (population : Fin m × Bool → DistanceVector n) :
    (∫ s : Fin m → PairDraw n, dispersion (sweep population s) ∂(drawLaw n m)) -
      dispersion population =
      (2 * (m : ℝ) / 3 - 1 / 2) *
        ∑ i : Fin m, distSq (population (i, false)) (population (i, true)) := by
  sorry

theorem quartet_score_rule (d : DistanceVector 4) :
    firstMin (fun j => quartetQ d (pairs j).1 (pairs j).2) = quartet d := by
  sorry

theorem quartet_survival_integral {α : ℝ} (hα : 0 ≤ α) (r : Mask 4)
    (x y : DistanceVector 4) (j : Fin 3) :
    conditionalSplit α r x y j =
      ∫ z : ℝ, (∏ i : Fin 3, if i = j then 1 else
        survival (scoreLaw α r x y i) (decide (i < j)) z) ∂(scoreLaw α r x y j) := by
  sorry

theorem decreasing_example :
    quartet decreasingFirst = 0 ∧ quartet decreasingSecond = 1 ∧
    transition 1 decreasingFirst decreasingSecond = ![17 / 36, 19 / 36, 0] := by
  sorry

theorem increasing_example :
    quartet increasingFirst = 0 ∧ quartet increasingSecond = 0 ∧
    transition 1 increasingFirst increasingSecond = ![398 / 405, 7 / 810, 7 / 810] := by
  sorry

end OperatorFlowSolution
