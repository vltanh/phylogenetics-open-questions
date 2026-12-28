import QuartetCurvature.Defs

noncomputable section
open scoped BigOperators Classical

namespace QuartetCurvatureChallenge

theorem quartet_factorization (s : Split) (f : Edges) (hf : interior f) (p : PatternClass) :
    let (u,v,w) := parityTriple s p
    probability s f p =
      (1 + spin u * f 0 * f 1) * (1 + spin v * f 2 * f 3) *
        (1 + spin w * modelConditional f u v) / 8 := by
  sorry

theorem conditional_fit (p : Frequency) (hp : positiveDistribution p) (s : Split)
    (hr : 0 < meanU p s ∧ meanU p s < 1) (hs : 0 < meanV p s ∧ meanV p s < 1)
    (hz : 0 < conditionalMean p s 0 0) (hRank : rankResidual p s = 0)
    (hFit : interior (fittedFromMargins p s)) :
    uniqueBoxMaximum p s (fittedFromMargins p s) := by
  sorry

theorem score_product_factor (p : Frequency) (hp : positiveDistribution p) (s : Split)
    (hr : 0 < meanU p s ∧ meanU p s < 1) (hs : 0 < meanV p s ∧ meanV p s < 1)
    (hz : 0 < conditionalMean p s 0 0) (hRank : rankResidual p s = 0)
    (hFit : interior (fittedFromMargins p s)) :
    let r := meanU p s
    let v := meanV p s
    let correction := 1 - (meanUV p s - r*v)^2 / ((1-r^2)*(1-v^2))
    0 < detH p s (fittedFromMargins p s) ∧
      detG p s (fittedFromMargins p s) = correction * detH p s (fittedFromMargins p s) := by
  sorry

theorem residual_endpoints :
    0 < rankResidual (witness 0.3873014828) .split13 ∧
      rankResidual (witness 0.3873014830) .split13 < 0 := by
  sorry

theorem certificate_enclosures (tau : ℝ)
    (hRange : tau ∈ Set.Icc (0.3873014828 : ℝ) 0.3873014830)
    (hRank : rankResidual (witness tau) .split13 = 0) :
    let p := witness tau
    let a := fittedFromMargins p .split12
    let b := fittedFromMargins p .split13
    positiveDistribution p ∧ interior a ∧ interior b ∧
    -1.5985 < logLikelihood p .split12 a ∧ logLikelihood p .split13 b < -1.6386 ∧
    1.6381 < detH p .split12 a ∧ detH p .split13 b < 1.1062 ∧
    1.54 < detG p .split12 a ∧ detG p .split13 b < 0.97 ∧
    sandwichDet p .split12 a < 0.59 ∧ 0.77 < sandwichDet p .split13 b := by
  sorry

theorem open_reversal :
    ∃ (p : Frequency) (epsilon : ℝ), positiveDistribution p ∧ 0 < epsilon ∧
      ∀ q : Frequency, positiveDistribution q → (∀ i, |q i - p i| < epsilon) → reversal q := by
  sorry

theorem finite_alignment_reversal :
    ∃ counts : PatternClass → ℕ, (∀ p, 0 < counts p) ∧
      ∀ copies : ℕ, 0 < copies → reversal (normalizedCounts (fun i => copies * counts i)) := by
  sorry

theorem equal_pendant_order (a n0 aCount bCount : ℝ) (ha : 0 < a ∧ a < 1)
    (hn : 0 < aCount ∧ aCount < bCount ∧ bCount < n0)
    (hFitA : 0 < equalPendantOptimum a n0 aCount ∧ equalPendantOptimum a n0 aCount < 1)
    (hFitB : 0 < equalPendantOptimum a n0 bCount ∧ equalPendantOptimum a n0 bCount < 1) :
    equalPendantLog a n0 aCount < equalPendantLog a n0 bCount ∧
      1 / equalPendantInfo n0 aCount < 1 / equalPendantInfo n0 bCount := by
  sorry

end QuartetCurvatureChallenge
