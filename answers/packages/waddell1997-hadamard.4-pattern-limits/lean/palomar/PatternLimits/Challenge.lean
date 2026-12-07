import PatternLimits.Defs

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open PatternLimits

namespace PatternLimitsChallenge

variable {S A Ω : Type*} [Fintype S] [Fintype A] [MeasurableSpace Ω]

theorem prescribed_frequency_limit_of_classwise
    (m : Model S A Ω) (p : A → ℝ)
    (hEntry : ∀ C, ReachableClass m.initial m.kernel C → 0 < m.law (entered m C))
    (hCover : ∀ᵐ ω ∂m.law, ∃ C, ReachableClass m.initial m.kernel C ∧ ω ∈ entered m C)
    (hStationary : ∀ C, ReachableClass m.initial m.kernel C →
      ∃ π, StationaryOn m.kernel C π)
    (hClasswise : ∀ C, ReachableClass m.initial m.kernel C →
      ∀ π, StationaryOn m.kernel C π →
        ∀ᵐ ω ∂m.law, ω ∈ entered m C →
          FrequenciesConverge m (classPattern m.emission π) ω) :
    let agrees := ∀ C, ReachableClass m.initial m.kernel C →
      ∀ π, StationaryOn m.kernel C π → classPattern m.emission π = p
    ((∀ᵐ ω ∂m.law, FrequenciesConverge m p ω) ↔ agrees) ∧
      (FrequenciesConvergeInProbability m p ↔ agrees) := by
  sorry

theorem refresh_row (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (x : S) :
    IsLaw (refresh ρ π x) := by
  sorry

theorem refresh_stationary (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (y : S) :
    ∑ x, π x * refresh ρ π x y = π y := by
  sorry

theorem positive_refresh_class (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ)
    (hρ : ρ ∈ Set.Ioc 0 1) (C : Set S) :
    ReachableClass π (refresh ρ π) C ↔ C = {s | 0 < π s} := by
  sorry

omit [Fintype S] in
theorem zero_refresh_class (π : S → ℝ) (C : Set S) :
    ReachableClass π (refresh 0 π) C ↔ ∃ x, 0 < π x ∧ C = {x} := by
  sorry

theorem refresh_power [DecidableEq S] (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (j : ℕ) :
    Matrix.of (refresh ρ π) ^ j =
      Matrix.of (refresh (1 - (1 - ρ)^j) π) := by
  sorry

theorem refresh_lag_covariance [DecidableEq S] (π : S → ℝ) (hπ : IsLaw π) (ρ : ℝ) (g : S → ℝ) (j : ℕ) :
    let p := ∑ s, π s * g s
    (∑ s, π s * g s * ∑ t, (Matrix.of (refresh ρ π) ^ j) s t * g t) - p^2 =
      (1 - ρ)^j * ∑ s, π s * (g s - p)^2 := by
  sorry

theorem refresh_zero_variance (π : S → ℝ) (hπ : IsLaw π) (g : S → ℝ) :
    let p := ∑ s, π s * g s
    (∑ s, π s * (g s - p)^2) = 0 ↔ ∀ s, 0 < π s → g s = p := by
  sorry

theorem binary_mismatch_values :
    b (1 / 2) (Real.log 2) = 1 / 4 ∧ b (3 / 2) (Real.log 2) = 7 / 16 ∧
      mixedMismatch (Real.log 2) = 11 / 32 := by
  sorry

theorem distanceEstimate_round_trip (t : ℝ) (ht : 0 ≤ t) :
    distanceEstimate (mixedMismatch t) = t := by
  sorry

theorem binary_inverse_separation :
    distanceEstimate (1 / 4) < Real.log 2 ∧ Real.log 2 < distanceEstimate (7 / 16) := by
  sorry

theorem distanceEstimate_tendsto {f : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Tendsto f atTop (𝓝 (mixedMismatch t))) :
    Tendsto (fun n => distanceEstimate (f n)) atTop (𝓝 t) := by
  sorry

end PatternLimitsChallenge
