import PatternLimits.Defs

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology
open PatternLimits

namespace PatternLimitsChallenge

variable {S A Ω : Type*} [Fintype S] [Fintype A] [MeasurableSpace Ω]

/-- Theorem 1, positive entry for every reachable class and almost sure entry into one. -/
theorem closed_class_entry (m : Model S A Ω) :
    (∀ C, ReachableClass m.initial m.kernel C → 0 < m.law (entered m C)) ∧
    (∀ᵐ ω ∂m.law, ∃ C, ReachableClass m.initial m.kernel C ∧ ω ∈ entered m C) := by
  sorry

/-- Theorem 1, the frequency law on each closed class, including periodic classes. -/
theorem classwise_frequency_limit (m : Model S A Ω) (C : Set S)
    (hC : ReachableClass m.initial m.kernel C)
    (π : S → ℝ) (hπ : StationaryOn m.kernel C π) :
    ∀ᵐ ω ∂m.law, ω ∈ entered m C → FrequenciesConverge m (classPattern m.emission π) ω := by
  sorry

/-- Theorem 1, existence and uniqueness of the stationary law within a reachable class. -/
theorem class_stationary_law (m : Model S A Ω) (C : Set S)
    (hC : ReachableClass m.initial m.kernel C) :
    ∃! π : S → ℝ, StationaryOn m.kernel C π := by
  sorry

/-- Theorem 1, expected frequency limits weighted by the class-entry probabilities. -/
theorem expected_frequency_limit (m : Model S A Ω) {k : ℕ}
    (C : Fin k → Set S) (hC : Function.Injective C)
    (hAll : ∀ D, ReachableClass m.initial m.kernel D ↔ ∃ i, C i = D)
    (π : Fin k → S → ℝ) (hπ : ∀ i, StationaryOn m.kernel (C i) (π i))
    (a : A) :
    Tendsto (fun n => ∫ ω, frequency m.observed n a ω ∂m.law) atTop
      (𝓝 (∑ i, (m.law (entered m (C i))).toReal * classPattern m.emission (π i) a)) := by
  sorry

/-- Theorem 1, precisely when a prescribed pattern vector is the a.s. or probability limit. -/
theorem prescribed_frequency_limit (m : Model S A Ω) (p : A → ℝ) (hp : IsLaw p) :
    let agrees := ∀ C, ReachableClass m.initial m.kernel C →
      ∀ π, StationaryOn m.kernel C π → classPattern m.emission π = p
    ((∀ᵐ ω ∂m.law, FrequenciesConverge m p ω) ↔ agrees) ∧
      (FrequenciesConvergeInProbability m p ↔ agrees) := by
  sorry

/-- Proposition 2, stationary one-site marginals and their exact lag covariance. -/
theorem refresh_covariance (m : Model S A Ω) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hK : m.kernel = refresh ρ m.initial) (a : A) (i j : ℕ) (hj : 0 < j) :
    let p := classPattern m.emission m.initial a
    let v := ∑ s, m.initial s * (m.emission s a - p)^2
    (m.law {ω | m.observed i ω = a}).toReal = p ∧
      (m.law {ω | m.observed i ω = a ∧ m.observed (i + j) ω = a}).toReal - p^2 =
        (1 - ρ)^j * v := by
  sorry

/-- Proposition 2, the refresh boundary and the criterion for a deterministic zero-refresh limit. -/
theorem refresh_frequency_limit (m : Model S A Ω) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hK : m.kernel = refresh ρ m.initial) (a : A) :
    let p := classPattern m.emission m.initial a
    let v := ∑ s, m.initial s * (m.emission s a - p)^2
    (0 < ρ → ∀ᵐ ω ∂m.law, Tendsto (fun n => frequency m.observed n a ω) atTop (𝓝 p)) ∧
    (ρ = 0 →
      (∀ᵐ ω ∂m.law, Tendsto (fun n => frequency m.observed n a ω) atTop
        (𝓝 (m.emission (m.hidden 0 ω) a))) ∧
      ((∀ᵐ ω ∂m.law, m.emission (m.hidden 0 ω) a = p) ↔ v = 0)) := by
  sorry

/-- Proposition 3, the mismatch marginal is fixed while the distance limit changes with refresh. -/
theorem binary_distance_example (m : Model Bool Bool Ω) (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (hπ : ∀ s, m.initial s = 1 / 2) (hK : m.kernel = refresh ρ m.initial)
    (hfirst : m.emission false true = b (1 / 2) (Real.log 2))
    (hsecond : m.emission true true = b (3 / 2) (Real.log 2)) :
    let estimate := fun n ω => distanceEstimate (frequency m.observed n true ω)
    let low := distanceEstimate (1 / 4)
    let high := distanceEstimate (7 / 16)
    m.emission false true = 1 / 4 ∧ m.emission true true = 7 / 16 ∧
      mixedMismatch (Real.log 2) = 11 / 32 ∧
      (∀ i, (m.law {ω | m.observed i ω = true}).toReal = 11 / 32) ∧
      low < Real.log 2 ∧ Real.log 2 < high ∧
      (0 < ρ → ∀ᵐ ω ∂m.law, Tendsto (fun n => estimate n ω) atTop (𝓝 (Real.log 2))) ∧
      (ρ = 0 →
        (m.law {ω | Tendsto (fun n => estimate n ω) atTop (𝓝 low)}).toReal = 1 / 2 ∧
        (m.law {ω | Tendsto (fun n => estimate n ω) atTop (𝓝 high)}).toReal = 1 / 2) := by
  sorry

end PatternLimitsChallenge
