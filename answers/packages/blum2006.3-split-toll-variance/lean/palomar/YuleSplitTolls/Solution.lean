import YuleSplitTolls.PalomarDefs

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace YuleSplitTollsChallenge

theorem exact_moment_transfer (h : ℕ → ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    mean h n = transfer (splitMean h) n ∧
    variance h n = transfer (splitInnovation h) n := by
  sorry

theorem variance_scales (h : ℕ → ℕ → ℝ) (β c : ℝ) (hb : 0 ≤ β) (hc : 0 < c)
    (hs : Tendsto (fun n : ℕ => splitInnovation h n / Real.rpow n (2 * β))
      atTop (𝓝 c)) :
    (β < 1/2 → Tendsto (fun n : ℕ => variance h n / n) atTop
      (𝓝 (2 * ∑' j : ℕ, splitInnovation h j / ((j : ℝ) * (j + 1))))) ∧
    (β = 1/2 → Tendsto (fun n : ℕ => variance h n / (n * Real.log n))
      atTop (𝓝 (2 * c))) ∧
    (1/2 < β → Tendsto (fun n : ℕ => variance h n / Real.rpow n (2 * β))
      atTop (𝓝 (c * (2 * β + 1) / (2 * β - 1)))) := by
  sorry

theorem identical_family_variances (f : Family) (β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    mean (familyToll f β) n = 0 ∧
    variance (familyToll f β) n = commonVariance β n := by
  sorry

theorem cutoff_concentration :
    ∃ C : ℝ, 0 < C ∧ ∀ (n K : ℕ), 4 ≤ K → K ≤ n →
      mean (cutoffToll K) n =
        (if n ≤ K then (n : ℝ) else 0) +
          2 * n * ∑ j ∈ Finset.Ico 4 (min (K + 1) n), 1 / (j + 1 : ℝ) ∧
      variance (cutoffToll K) n ≤ C * n * K := by
  sorry

theorem subcritical_gaussian (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1/2) :
    gaussianLimit .edge β 1 ∧ gaussianLimit .quarter β 1 := by
  sorry

theorem critical_distinct_gaussians :
    gaussianLimit .edge (1/2) (1/2) ∧ gaussianLimit .quarter (1/2) 1 := by
  sorry

theorem supercritical_edge_collapse (β : ℝ) (hb : 1/2 < β) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n : ℕ => (powerScaledLaw .edge β n) {x | ε < |x|}) atTop (𝓝 0) := by
  sorry

theorem supercritical_quarter_fixed_point (β : ℝ) (hb : 1/2 < β) :
    ∃ ν : Measure ℝ, squareIntegrableCentered ν ∧ quarterFixedPoint β ν ∧
      (∀ ν' : Measure ℝ, squareIntegrableCentered ν' → quarterFixedPoint β ν' → ν' = ν) ∧
      Tendsto (fun n : ℕ => quadraticTransportSquared (powerScaledLaw .quarter β n) ν)
        atTop (𝓝 0) ∧
      (∫ x, x^2 ∂ν) = (2 * β + 1) / (2 * β - 1) ∧
      (β = 1 → Integrable (fun x : ℝ => x^3) ν ∧ (∫ x, x^3 ∂ν) = 9/4) := by
  sorry

end YuleSplitTollsChallenge
