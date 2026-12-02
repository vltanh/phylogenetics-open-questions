import CriticalCensus.Core

namespace CriticalCensus

noncomputable section

open scoped BigOperators

/-- Section 2, root-independent support at all sufficiently large depths. -/
theorem common_support {q b : ℕ} (M : Channel q) (hb : 2 ≤ b) (hM : rowStochastic M) (hPrim : primitive M) :
    ∃ H : ℕ, 0 < H ∧ ∀ n ≥ H, ∀ i j c,
      0 < censusMass b M n i c ↔ 0 < censusMass b M n j c := by
  -- Match the residual depth-block censuses and use pure blocks for the divisible part.
  sorry

/-- Section 2, full-rank integer lattice in common depth-H coordinates. -/
theorem lattice_exists {d b : ℕ} (M : Channel (d + 1)) (hb : 2 ≤ b)
    (hM : rowStochastic M) (hPrim : primitive M) :
    ∃ (H : ℕ) (B : MatrixR d), 0 < H ∧ latticeBasisAt b M H B := by
  -- The support contains zero and a nonzero multiple of every coordinate vector.
  sorry

/-- Lemma 2, uniform modulus on a fundamental dual cube. -/
theorem fourier_decay {d b H : ℕ} (M : Channel (d + 1)) (B : MatrixR d) (hb : 2 ≤ b)
    (hM : rowStochastic M) (basis : latticeBasisAt b M H B) :
    ∃ c : ℝ, 0 < c ∧ ∀ h ≥ H, ∀ i t,
      (∀ k, -Real.pi ≤ t k ∧ t k ≤ Real.pi) →
      ‖characteristic b M h B i t‖ ≤
        Real.exp (-c * (b : ℝ) ^ h * dot t t) := by
  -- Use positivity of the depth-H covariance near zero and compactness elsewhere, then condition on depth h-H.
  sorry

/-- Section 4, stationary average root-conditional normalized covariance. -/
theorem covariance_gramian {d b n : ℕ} (M : Channel (d + 1)) (π : Fin (d + 1) → ℝ)
    (hb : 2 ≤ b) (hM : rowStochastic M) (hπ : stationary M π) :
    (∑ i, π i • finiteCovariance (b ^ n) (censusMass b M n i)
      (normalizedPosition b n (1 : MatrixR d) π)) =
      gramian (reducedMean b M) (innovationCovariance M π) n := by
  -- Add mutually orthogonal martingale innovations and average the one-generation covariances under stationarity.
  sorry

/-- Sections 2 and 4, eventual positive definiteness with sparse channels. -/
theorem gramian_positive {d b : ℕ} (M : Channel (d + 1)) (π : Fin (d + 1) → ℝ)
    (hb : 2 ≤ b) (hM : rowStochastic M) (hPrim : primitive M) (hπ : stationary M π) :
    ∃ H : ℕ, 0 < H ∧ ∀ n ≥ H,
      positiveDefinite (gramian (reducedMean b M) (innovationCovariance M π) n) := by
  -- The common support affinely spans all reduced count coordinates.
  sorry

/-- Lemma 3, uniform rounded Gaussian approximation to any deterministic block array. -/
theorem conditional_lattice_approximation {d b H : ℕ} (M : Channel (d + 1)) (π : Fin (d + 1) → ℝ)
    (B : MatrixR d) (hb : 2 ≤ b) (hM : rowStochastic M) (hπ : stationary M π)
    (basis : latticeBasisAt b M H B) (hs : controlledSpectrum (reducedMean b M)) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ k : ℕ,
      k = ⌈K * Real.log n / Real.log b⌉₊ → k ≤ n →
      ∀ roots : List (Fin (d + 1)), roots.length = b ^ k →
      let law := arrayMass b (n - k) M roots
      let position := normalizedPosition b n B π
      let mean := finiteMean (b ^ n) law position
      let cov := finiteCovariance (b ^ n) law position
      latticeTV (arrayOnLattice (b ^ n) law (projectedCounts B))
        (roundedGaussian b n B π mean cov) ≤ C / (n : ℝ) ^ 2 := by
  -- Bound block moments, invert Fourier on the exact lattice, and sum the local errors on a polynomial radius.
  sorry

/-- Lemma 4, late powers controlled by the covariance Gramian. -/
theorem late_power_gramian {d : ℕ} (A W : MatrixR d) (H : ℕ)
    (hs : controlledSpectrum A.transpose) (hW : loewner 0 W)
    (hH : positiveDefinite (gramian A W H)) :
    ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ h ≥ h₀, ∀ j ≤ h / 2,
      loewner (A ^ (h + j) * (A ^ (h + j)).transpose)
        ((C / (h : ℝ)) • gramian A W h) := by
  -- Use polynomial evaluations in each critical Jordan block and overlap of the positive H-step Gramians.
  sorry

/-- Theorem 1, pairwise Gaussian total variation approximation. -/
theorem gaussian_tv_profile {d b : ℕ} (M : Channel (d + 1)) (π : Fin (d + 1) → ℝ)
    (hb : 2 ≤ b) (hM : rowStochastic M) (hPrim : primitive M) (hπ : stationary M π)
    (hs : controlledSpectrum (reducedMean b M)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ i j,
      |censusTV b M n i j - gaussianProfile b M π n i j| ≤ C * Real.log n / (n : ℝ) := by
  -- Average the conditional Gaussians and cancel the centered first-order translation terms before rounding.
  sorry

/-- Theorem 1, root-uniform upper rate at or below the critical threshold. -/
theorem root_tv_upper {d b : ℕ} (M : Channel (d + 1)) (hb : 2 ≤ b) (hM : rowStochastic M)
    (hPrim : primitive M) (hs : controlledSpectrum (reducedMean b M)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ i j,
      censusTV b M n i j ≤ C / Real.sqrt n := by
  -- The Gramian bound controls all root mean differences in the Gaussian profile.
  sorry

/-- Theorem 1, a fixed pair has matching lower rate at equality. -/
theorem critical_pair_lower {d b : ℕ} (M : Channel (d + 1)) (hb : 2 ≤ b) (hM : rowStochastic M)
    (hPrim : primitive M) (hs : controlledSpectrum (reducedMean b M))
    (critical : ∃ (ζ : ℂ) (v : Fin d → ℂ),
      eigenPair (reducedMean b M).transpose ζ v ∧ ‖ζ‖ = 1) :
    ∃ i j : Fin (d + 1), ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      c / Real.sqrt n ≤ censusTV b M n i j := by
  -- A critical dual eigenvector separates a fixed pair and sees exactly linear Gramian variance.
  sorry

/-- Theorem 5, transient-type total variation equals survival. -/
theorem erasure_tv (b n : ℕ) (p : ℝ) (hb : 2 ≤ b) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    censusTV b (erasure p) n 0 1 = 1 - extinctionIterate b p n := by
  -- The absorbing root always produces zero transient counts, and the other root follows the binomial offspring recursion.
  sorry

/-- Theorem 5, positive distance throughout the supercritical transient range. -/
theorem erasure_survives (b : ℕ) (p : ℝ) (hb : 2 ≤ b) (hp : 0 < p) (hp₁ : p < 1)
    (hSuper : 1 < (b : ℝ) * p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ censusTV b (erasure p) n 0 1 := by
  -- The probability generating function is below the diagonal immediately to the left of one.
  sorry

end

end CriticalCensus
