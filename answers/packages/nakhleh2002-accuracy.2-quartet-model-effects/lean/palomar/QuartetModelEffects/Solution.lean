import QuartetModelEffects.Main

open Filter MeasureTheory
open scoped BigOperators Topology

open QuartetModelEffects

namespace QuartetModelEffectsChallenge

theorem quartetLikelihood (NJ : Bool) (β : ℝ) (μ : Measure ℝ) (ell h : ℝ)
    (hβ : 0 < β ∧ β < 1 / 2) (hμ : RateConditions μ) (hell : 0 < ell) (hh : 0 < h) :
    0 < scale NJ β μ ell ∧
    Tendsto (success NJ β μ ell h) atTop (nhds (symmetricNormalCdf (h / scale NJ β μ ell))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      |success NJ β μ ell h m - symmetricNormalCdf (h / scale NJ β μ ell)| ≤
        C * (if NJ then Real.log m else 1) / Real.sqrt m := by
  apply QuartetModelEffects.quartetLikelihood
  all_goals assumption

theorem shortPendants (β : ℝ) (μ : Measure ℝ)
    (hβ : 0 < β ∧ β < 1 / 2) (hμ : RateConditions μ) :
    Tendsto (fun ell => njScaleSq β μ ell / ell ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 + 3 * jumpSquare β) * ∫ r, r ^ 2 ∂μ)) ∧
    Tendsto (fun ell => mpScaleSq β μ ell / ell ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((4 * jumpSquare β) * ∫ r, r ^ 2 ∂μ)) := by
  apply QuartetModelEffects.shortPendants
  all_goals assumption

theorem benchmarkScale (NJ : Bool) :
    let JC := scale NJ (1 / 3) (Measure.dirac 1) (1 / 5)
    let K2P := scale NJ (1 / 6) (Measure.dirac 1) (1 / 5)
    let JCg := scale NJ (1 / 3) (gammaRate 1) (1 / 5)
    let K2Pg := scale NJ (1 / 6) (gammaRate 1) (1 / 5)
    JC < K2P ∧ JC < JCg ∧ K2P < K2Pg ∧ JCg < K2Pg := by
  apply QuartetModelEffects.benchmarkScale
  all_goals assumption

theorem deepGamma (NJ : Bool) (β k : ℝ) (hβ : 0 < β ∧ β < 1 / 2) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun ell => scale NJ β (gammaRate k) ell / ell ^ (k + 1)) atTop (nhds C) := by
  apply QuartetModelEffects.deepGamma
  all_goals assumption

theorem deepJC (NJ : Bool) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun ell => scale NJ (1 / 3) (Measure.dirac 1) ell / Real.exp (8 * ell / 3))
        atTop (nhds C) := by
  apply QuartetModelEffects.deepJC
  all_goals assumption

theorem deepReversal (NJ : Bool) (β k h : ℝ)
    (hβ : 0 < β ∧ β < 1 / 2) (hk : 0 < k) (hh : 0 < h) :
    ∀ᶠ ell : ℝ in atTop, ∀ᶠ m : ℕ in atTop,
      success NJ (1 / 3) (Measure.dirac 1) ell h m <
        success NJ β (gammaRate k) ell h m := by
  apply QuartetModelEffects.deepReversal
  all_goals assumption

end QuartetModelEffectsChallenge
