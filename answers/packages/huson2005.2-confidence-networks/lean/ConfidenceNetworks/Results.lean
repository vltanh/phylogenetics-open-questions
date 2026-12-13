import ConfidenceNetworks.Defs

open MeasureTheory Finset
open scoped BigOperators

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem weighted_gaussian_contrasts (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (size : 2 ≤ n) (law : PrecisionGaussian μ W θ «Σ» w) :
    PrecisionGaussian μ (fun ω => gaussianRows (W ω) θ w) (fun _ => 0) «Σ» (fun _ => 1) := by
  sorry

theorem exact_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (size : 2 ≤ n) (nonempty : S.Nonempty)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : ∀ j ∈ S, 0 ≤ θ j) (positiveScales : ∀ j ∈ S, 0 < a j) :
    probability μ α n (fun ω k => ∀ j ∈ S, covers (W ω) θ w a S k j) = 1 - α := by
  sorry

theorem marginal_formula (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (j : Fin p) (size : 2 ≤ n) (hj : j ∈ S)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : 0 ≤ θ j) (positiveScales : ∀ k ∈ S, 0 < a k) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k j) =
      marginalAverage μ W w a S α (ratio «Σ» a j) := by
  sorry

theorem balance_criterion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (i j : Fin p) (size : 2 ≤ n)
    (hi : i ∈ S) (hj : j ∈ S) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ k ∈ S, 0 ≤ θ k)
    (positiveScales : ∀ k ∈ S, 0 < a k)
    (interiorMass : 0 < probability μ α n
      (fun ω k => ∃ q > 0, threshold (W ω) w a S k = some q)) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k i) =
      probability μ α n (fun ω k => covers (W ω) θ w a S k j) ↔
        ratio «Σ» a i = ratio «Σ» a j := by
  sorry

theorem circular_column_inverse {t : ℕ} (i j a b : Fin t) (size : 3 ≤ t)
    (ij : i < j) (ab : a < b) :
    circularCoefficient (splitColumn a b) i j = if i = a ∧ j = b then 1 else 0 := by
  sorry

theorem same_data_projection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (choose : Ω → Fin (n+1) → Finset (Fin p))
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j) (subset : ∀ ω k, choose ω k ⊆ S) :
    1 - α ≤ probability μ α n (fun ω k => ∀ j ∈ choose ω k, covers (W ω) θ w a S k j) := by
  sorry

theorem independent_selection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (pilot : Set Ω)
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j)
    (independent : ∀ U : Set (Readings n p), MeasurableSet U →
      μ (pilot ∩ W ⁻¹' U) = μ pilot * μ (W ⁻¹' U)) :
    probability μ α n (fun ω k => ω ∈ pilot ∧ ∀ j ∈ S, covers (W ω) θ w a S k j) =
      (μ pilot).toReal * (1 - α) := by
  sorry

end ConfidenceNetworks
