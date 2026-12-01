import Mathlib

noncomputable section
open scoped BigOperators
open Set

-- BEGIN SHARED DEFINITIONS
namespace RateMoment

structure RateLaw (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  rate : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  rate_nonneg : ∀ i, 0 ≤ rate i
  total : ∑ i, weight i = 1
  mean : ∑ i, weight i * rate i = 1

variable {ι : Type*} [Fintype ι]

def secondMoment (μ : RateLaw ι) : ℝ := ∑ i, μ.weight i * μ.rate i ^ 2

def correlation (μ : RateLaw ι) (t : ℝ) : ℝ :=
  ∑ i, μ.weight i * Real.exp (-t * μ.rate i)

def tiltedSlope (μ : RateLaw ι) (t : ℝ) : ℝ :=
  ∑ i, μ.weight i * μ.rate i * Real.exp (-t * μ.rate i)

/-- Zero-weight categories do not count as part of the support. -/
def Positive (μ : RateLaw ι) : Prop :=
  ∀ i, 0 < μ.weight i → 0 < μ.rate i

def upperEnvelope (M t : ℝ) : ℝ :=
  1 - 1 / M + Real.exp (-M * t) / M

/-- A finite rate law of any number of categories can realize this correlation. -/
def Attainable (M t c : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (n : ℕ) (μ : RateLaw (Fin n)),
    secondMoment μ ≤ M ∧ correlation μ t = c

def PositiveAttainable (M t c : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (n : ℕ) (μ : RateLaw (Fin n)),
    Positive μ ∧ secondMoment μ ≤ M ∧ correlation μ t = c

def NoisyAttainable (M t y ε : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (n : ℕ) (μ : RateLaw (Fin n)),
    secondMoment μ ≤ M ∧ |correlation μ t - y| ≤ ε

/-- The two probabilities of a binary root-to-tip contrast. -/
def sameProbability (μ : RateLaw ι) (t : ℝ) : ℝ := (1 + correlation μ t) / 2

def differentProbability (μ : RateLaw ι) (t : ℝ) : ℝ := (1 - correlation μ t) / 2

end RateMoment
-- END SHARED DEFINITIONS

namespace RateMomentChallenge

open RateMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem correlation_upper (μ : RateLaw ι) {M t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M) (ht : 0 ≤ t) :
    correlation μ t ≤ upperEnvelope M t := by
  sorry

theorem correlation_upper_strict (μ : RateLaw ι) (hp : Positive μ) {M t : ℝ}
    (hM : 1 < M) (h2 : secondMoment μ ≤ M) (ht : 0 < t) :
    correlation μ t < upperEnvelope M t := by
  sorry

theorem attainable_iff {M t c : ℝ} (hM : 1 ≤ M) :
    Attainable M t c ↔ 0 ≤ t ∧ Real.exp (-t) ≤ c ∧ c ≤ upperEnvelope M t := by
  sorry

theorem positive_attainable_iff {M t c : ℝ} (hM : 1 < M) (ht : 0 < t) :
    PositiveAttainable M t c ↔ Real.exp (-t) ≤ c ∧ c < upperEnvelope M t := by
  sorry

theorem moment_one_iff {t c : ℝ} :
    Attainable 1 t c ↔ 0 ≤ t ∧ c = Real.exp (-t) := by
  sorry

theorem length_region_iff {M t c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hc1 : c < 1) :
    Attainable M t c ↔
      -Real.log c ≤ t ∧ (1 - M * (1 - c) ≤ 0 ∨
        t ≤ -Real.log (1 - M * (1 - c)) / M) := by
  sorry

theorem noisy_attainable_iff {M t y ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) :
    NoisyAttainable M t y ε ↔
      0 ≤ t ∧ Real.exp (-t) ≤ y + ε ∧ y - ε ≤ upperEnvelope M t := by
  sorry

theorem attainable_mono {M N t c : ℝ} (hMN : M ≤ N)
    (h : Attainable M t c) : Attainable N t c := by
  sorry

theorem inverse_error_bound (μ : RateLaw ι) {M T s t : ℝ}
    (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |s - t| ≤ Real.exp (M * T) * |correlation μ s - correlation μ t| := by
  sorry

theorem optimal_local_condition {M T : ℝ} (hM : 1 ≤ M) (hT : 0 ≤ T) :
    IsGreatest {C : ℝ | ∃ (n : ℕ) (μ : RateLaw (Fin n)),
      secondMoment μ ≤ M ∧ C = 1 / tiltedSlope μ T} (Real.exp (M * T)) := by
  sorry

theorem inverse_error_with_law_mismatch (μ : RateLaw ι) (ν : RateLaw κ)
    {M T s t ε η : ℝ} (hM : 1 ≤ M) (h2 : secondMoment μ ≤ M)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hlaw : |correlation μ s - correlation ν s| ≤ η)
    (hobs : |correlation ν s - correlation μ t| ≤ ε) :
    |s - t| ≤ Real.exp (M * T) * (η + ε) := by
  sorry

theorem binary_contrast_valid (μ : RateLaw ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sameProbability μ t ∧ 0 ≤ differentProbability μ t ∧
      sameProbability μ t + differentProbability μ t = 1 ∧
      sameProbability μ t - differentProbability μ t = correlation μ t := by
  sorry

theorem arbitrarily_close_readouts {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (μ : RateLaw (Fin n)), |correlation μ 1 - correlation μ 2| < ε := by
  sorry

end RateMomentChallenge
