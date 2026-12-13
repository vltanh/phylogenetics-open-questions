import SweepTracts.Defs

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace SweepTractsChallenge

open SweepTracts

theorem concordance_profile (p q a x : ℝ) (hp : 0 ≤ p ∧ p < 1)
    (hq : p < q ∧ q < 1) (ha : 0 < a) :
    q ≤ concordance p a x ↔ |x| ≤ Real.log ((1 - p) / (q - p)) / a := by
  sorry

theorem overlay_covariance (p joint x y xy : ℝ) :
    twoSiteConcordance p joint x y xy - overlay p x * overlay p y =
      covarianceAfterCapture p (joint - p ^ 2) x y xy := by
  sorry

theorem integrated_concordance_gain (p a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, (concordance p a x - p)) = 2 * (1 - p) / a := by
  sorry

theorem one_sided_mean_addition {I J : Type} [Fintype I] [Fintype J]
    (captureWeight : I → ℝ) (neutralWeight : J → ℝ) (reach : I → ℝ)
    (residual : I → J → ℝ) (μ : ℝ)
    (hc : (∑ i, captureWeight i) = 1) (hn : (∑ j, neutralWeight j) = 1)
    (hstationary : ∀ i, (∑ j, neutralWeight j * residual i j) = μ) :
    (∑ i, ∑ j, captureWeight i * neutralWeight j * (reach i + residual i j)) =
      (∑ i, captureWeight i * reach i) + μ := by
  sorry

theorem exponential_core_transform (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z) :
    (∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        a ^ 2 * Real.exp (-(a + z) * (x + y))) = (a / (a + z)) ^ 2 := by
  sorry

theorem markov_capture_transform (a β δ z : ℝ) (i : Bool)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hz : 0 ≤ z) :
    (∫ t in Set.Ioi (0 : ℝ),
        a * Real.exp (-(a + z) * t) * (1 - z / (β + z) * boundaryConcordance β δ t i)) =
      markovTransform a β δ z i := by
  sorry

theorem concordant_conditional_gain (a β δ : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) :
    2 * oneSideMean a β δ true - 2 / β = 2 * (β + δ) / (a * (a + β + δ)) := by
  sorry

end SweepTractsChallenge
