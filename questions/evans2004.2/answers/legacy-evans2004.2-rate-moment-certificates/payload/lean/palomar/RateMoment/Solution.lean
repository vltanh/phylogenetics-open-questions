import RateMoment.Main

noncomputable section
open scoped BigOperators
open Set

namespace RateMomentChallenge

open RateMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem correlation_upper (μ : RateLaw ι) {M t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M) (ht : 0 ≤ t) :
    correlation μ t ≤ upperEnvelope M t := by
  exact RateMoment.correlation_upper μ hM h2 ht

theorem correlation_upper_strict (μ : RateLaw ι) (hp : Positive μ) {M t : ℝ}
    (hM : 1 < M) (h2 : secondMoment μ ≤ M) (ht : 0 < t) :
    correlation μ t < upperEnvelope M t := by
  exact RateMoment.correlation_upper_strict μ hp hM h2 ht

theorem attainable_iff {M t c : ℝ} (hM : 1 ≤ M) :
    Attainable M t c ↔ 0 ≤ t ∧ Real.exp (-t) ≤ c ∧ c ≤ upperEnvelope M t := by
  exact RateMoment.attainable_iff hM

theorem positive_attainable_iff {M t c : ℝ} (hM : 1 < M) (ht : 0 < t) :
    PositiveAttainable M t c ↔ Real.exp (-t) ≤ c ∧ c < upperEnvelope M t := by
  exact RateMoment.positive_attainable_iff hM ht

theorem moment_one_iff {t c : ℝ} :
    Attainable 1 t c ↔ 0 ≤ t ∧ c = Real.exp (-t) := by
  exact RateMoment.moment_one_iff

theorem length_region_iff {M t c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c < 1) :
    Attainable M t c ↔
      -Real.log c ≤ t ∧ (1 - M * (1 - c) ≤ 0 ∨
        t ≤ -Real.log (1 - M * (1 - c)) / M) := by
  exact RateMoment.length_region_iff hM hc hc1

theorem noisy_attainable_iff {M t y ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    NoisyAttainable M t y ε ↔
      0 ≤ t ∧ Real.exp (-t) ≤ y + ε ∧ y - ε ≤ upperEnvelope M t := by
  exact RateMoment.noisy_attainable_iff hM hε

theorem attainable_mono {M N t c : ℝ} (hMN : M ≤ N)
    (h : Attainable M t c) : Attainable N t c := by
  exact RateMoment.attainable_mono hMN h

theorem inverse_error_bound (μ : RateLaw ι) {M T s t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |s - t| ≤ Real.exp (M * T) * |correlation μ s - correlation μ t| := by
  exact RateMoment.inverse_error_bound μ hM h2 hs ht

theorem optimal_local_condition {M T : ℝ} (hM : 1 ≤ M) (hT : 0 ≤ T) :
    IsGreatest {C : ℝ | ∃ (n : ℕ) (μ : RateLaw (Fin n)),
      secondMoment μ ≤ M ∧ C = 1 / tiltedSlope μ T} (Real.exp (M * T)) := by
  exact RateMoment.optimal_local_condition hM hT

theorem inverse_error_with_law_mismatch (μ : RateLaw ι) (ν : RateLaw κ)
    {M T s t ε η : ℝ} (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hlaw : |correlation μ s - correlation ν s| ≤ η)
    (hobs : |correlation ν s - correlation μ t| ≤ ε) :
    |s - t| ≤ Real.exp (M * T) * (η + ε) := by
  exact RateMoment.inverse_error_with_law_mismatch μ ν hM h2 hs ht hlaw hobs

theorem binary_contrast_valid (μ : RateLaw ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sameProbability μ t ∧ 0 ≤ differentProbability μ t ∧
      sameProbability μ t + differentProbability μ t = 1 ∧
      sameProbability μ t - differentProbability μ t = correlation μ t := by
  exact RateMoment.binary_contrast_valid μ ht

theorem arbitrarily_close_readouts {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (μ : RateLaw (Fin n)), |correlation μ 1 - correlation μ 2| < ε := by
  exact RateMoment.arbitrarily_close_readouts hε

end RateMomentChallenge
