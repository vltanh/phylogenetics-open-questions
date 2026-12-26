import BlockInformation.Defs

open scoped BigOperators
open BlockInformation Filter

namespace BlockInformationChallenge

/-- Equation (1), local aligned-pattern information. -/
theorem exact_site_information : siteInformation = 57 / 52 := by
  sorry

/-- Section 3, the covariance derivative acts on the leaf contrast plane. -/
theorem contrast_row_sum (i : Fin 4) : (∑ j : Fin 4, splitContrast i j) = 0 := by
  sorry

/-- Equation (3), normalized two-hypothesis Gaussian information. -/
theorem exact_gaussian_information : gaussianInformation = 4 / 3 := by
  sorry

/-- Theorem 2, the exact block-to-site equality point. -/
theorem exact_crossover : siteInformation / gaussianInformation = 171 / 208 := by
  sorry

/-- Section 5, the per-block score means for both JC69 simple hypotheses. -/
theorem exact_score_means (b : ℕ) (hb : 0 < b) (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) :
    blockMean b (plusPattern q) = (2 / 3) * (1 - q) ∧
      blockMean b (minusPattern q) = -(2 / 3) * (1 - q) := by
  sorry

/-- Section 5, the exact variance of the block score at the star. -/
theorem exact_star_score_variance (b : ℕ) (hb : 0 < b) :
    blockSecondMoment b (plusPattern 1) = blockVariance b := by
  sorry

/-- Proposition 3, the finite-block direct-score efficiency. -/
theorem score_efficiency (b : ℕ) (hb : 0 < b) :
    gaussianInformation ^ 2 / blockVariance b = (4 / 3) / (1 + 2 / (9 * b : ℚ)) := by
  sorry

/-- Theorem 2, testing comparison from the two local-normal accuracy laws. -/
theorem crossover_accuracy (c κ : ℝ) (hc : 0 < c) (hκ : 0 ≤ κ)
    (hPhi : StrictMono Phi) :
    (Phi (c * Real.sqrt (57 / 52) / 2) <
      Phi (c * Real.sqrt (4 * κ / 3) / 2)) ↔ 171 / 208 < κ := by
  sorry

/-- Theorem 2, sufficient product-TV window for the jitter approximation. -/
theorem long_block_approximation (B b : ℕ → ℕ) (error : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (herr : ∀ n, 0 ≤ error n ∧ error n ≤
      C * (B n : ℝ) * (Real.log (b n : ℝ)) ^ 6 / Real.sqrt (b n : ℝ))
    (hbudget : Tendsto (fun n =>
      (B n : ℝ) * (Real.log (b n : ℝ)) ^ 6 / Real.sqrt (b n : ℝ)) atTop (nhds 0)) :
    Tendsto error atTop (nhds 0) := by
  sorry

/-- Theorem 4, a fixed aligned sample eventually dominates all global counts. -/
theorem finite_marker_beats_global (aligned global : ℕ → ℝ) (g : ℝ)
    (hgap : g < 1) (ha : Tendsto aligned atTop (nhds 1))
    (hg : Tendsto global atTop (nhds g)) :
    ∃ m, ∀ᶠ n in atTop, global n < aligned m := by
  sorry

end BlockInformationChallenge
