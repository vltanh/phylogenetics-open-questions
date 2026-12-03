module

public import CSMCConcentration.Main

@[expose] public section

namespace CSMCConcentrationChallenge
open CSMCConcentration MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]


/-- Theorem 1. Unbiasedness, both tail bounds, and almost sure convergence. -/
theorem concentration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Model S) (a : Draws S Ω) (R : ℕ) (B M : ℝ) (f : S → ℝ)
    (hR : 0 < R) (hB : 0 < B) (hM : 0 < M) (hf : Measurable f) (hb : Bounded f M)
    (hw : BoundedWeights d R B) (hZ : 0 < exactValue d R one)
    (hs : MultinomialDraws μ d a R) :
    (∀ N : ℕ, (∫ ω, estimate d a N R f ω ∂μ) = exactValue d R f) ∧
    (∀ (N : ℕ) (t : ℝ), 0 < t →
      (μ {ω | t ≤ |estimate d a N R f ω - exactValue d R f|}).toReal ≤
        2 * Real.exp (-(((N : ℝ) + 1) * t ^ 2) / (2 * R * M ^ 2 * B ^ (2 * R)))) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N => estimate d a N R f ω) atTop (nhds (exactValue d R f))) ∧
    (∀ (N : ℕ) (t : ℝ), 0 < t → t ≤ 2 * M →
      (μ {ω | t ≤ |posteriorEstimate d a N R f ω - posterior d R f|}).toReal ≤
        2 * Real.exp (-(((N : ℝ) + 1) * exactValue d R one ^ 2) / (8 * R * B ^ (2 * R))) +
        2 * Real.exp (-(((N : ℝ) + 1) * t ^ 2 * exactValue d R one ^ 2) /
          (32 * R * M ^ 2 * B ^ (2 * R)))) := by
  exact CSMCConcentration.concentration μ d a R B M f hR hB hM hf hb hw hZ hs

/-- Theorem 2. Normal limits for unnormalized integrals and posterior ratios.
The normalizer statement follows by taking a constant unit test. -/
theorem centralLimits (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Model S) (a : Draws S Ω) (R : ℕ) (B M : ℝ) (f : S → ℝ)
    (hR : 0 < R) (hB : 0 < B) (hM : 0 < M) (hf : Measurable f) (hb : Bounded f M)
    (hw : BoundedWeights d R B) (hZ : 0 < exactValue d R one)
    (hs : MultinomialDraws μ d a R) :
    NormalLimit μ (fun N ω =>
      Real.sqrt ((N : ℝ) + 1) * (estimate d a N R f ω - exactValue d R f))
      (asymptoticVariance d R f) ∧
    NormalLimit μ (fun N ω =>
      Real.sqrt ((N : ℝ) + 1) * (posteriorEstimate d a N R f ω - posterior d R f))
      (asymptoticVariance d R (fun x => f x - posterior d R f) / exactValue d R one ^ 2) := by
  exact CSMCConcentration.centralLimits μ d a R B M f hR hB hM hf hb hw hZ hs

end CSMCConcentrationChallenge
