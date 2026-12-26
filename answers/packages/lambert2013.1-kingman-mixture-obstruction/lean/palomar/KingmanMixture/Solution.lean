import KingmanMixture.Main

open MeasureTheory ProbabilityTheory KingmanMixture

namespace KingmanMixtureChallenge

theorem insert_shift_totals (xs : List ℝ) (z : ℝ) :
    ageSum (insertShift z xs) = ageSum xs + ((xs.length : ℝ) + 1) * z ∧
    ageSquareSum (insertShift z xs) =
      ageSquareSum xs + 2 * z * ageSum xs + ((xs.length : ℝ) + 1) * z ^ 2 := by
  exact KingmanMixture.insert_shift_totals xs z

theorem nodeCov_strictly_negative (k : ℕ) : nodeCov (k + 1) < 0 := by
  exact KingmanMixture.nodeCov_strictly_negative k

theorem sampled_pair_covariance_negative {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (h : WaitingMomentConditions μ W) (k : ℕ) :
    (∫ ω, pairStatistic W (k + 1) ω ∂μ) -
      (∫ ω, meanStatistic W (k + 1) ω ∂μ) ^ 2 < 0 := by
  exact KingmanMixture.sampled_pair_covariance_negative μ W h k

theorem no_mixed_iid_moments {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ) (h : WaitingMomentConditions μ W)
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) (k : ℕ) :
    ¬ ((∫ t, f t ∂ν) = (∫ ω, meanStatistic W (k + 1) ω ∂μ) ∧
       (∫ t, (f t) ^ 2 ∂ν) = (∫ ω, pairStatistic W (k + 1) ω ∂μ)) := by
  exact KingmanMixture.no_mixed_iid_moments μ W h ν f hf hf2 k

theorem mixture_cross_gap {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) (k : ℕ)
    (ha : (∫ t, f t ∂ν) = nodeMean (k + 1)) :
    -nodeCov (k + 1) ≤ (∫ t, (f t) ^ 2 ∂ν) - nodePair (k + 1) := by
  exact KingmanMixture.mixture_cross_gap ν f hf hf2 k ha

theorem constant_mixing_attains_gap {Λ : Type*} [MeasurableSpace Λ]
    (ν : Measure Λ) [IsProbabilityMeasure ν] (k : ℕ) :
    (∫ _ : Λ, nodeMean (k + 1) ∂ν) = nodeMean (k + 1) ∧
    (∫ _ : Λ, (nodeMean (k + 1)) ^ 2 ∂ν) - nodePair (k + 1) =
      -nodeCov (k + 1) := by
  exact KingmanMixture.constant_mixing_attains_gap ν k

theorem no_mixed_iid_moments_of_exponential_gaps {Ω Λ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (W : ℕ → Ω → ℝ)
    (hlaw : ∀ j, HasLaw (W j) (expMeasure (kingmanRate j)) μ)
    (hind : iIndepFun W μ)
    (ν : Measure Λ) [IsProbabilityMeasure ν] (f : Λ → ℝ)
    (hf : Integrable f ν) (hf2 : Integrable (fun t => (f t) ^ 2) ν) (k : ℕ) :
    ¬ ((∫ t, f t ∂ν) = (∫ ω, meanStatistic W (k + 1) ω ∂μ) ∧
       (∫ t, (f t) ^ 2 ∂ν) = (∫ ω, pairStatistic W (k + 1) ω ∂μ)) := by
  exact KingmanMixture.no_mixed_iid_moments_of_exponential_gaps μ W hlaw hind ν f hf hf2 k

end KingmanMixtureChallenge
