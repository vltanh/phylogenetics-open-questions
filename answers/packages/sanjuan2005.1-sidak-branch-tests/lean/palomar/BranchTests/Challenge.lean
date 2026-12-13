import BranchTests.Defs

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace BranchTestsChallenge

open BranchTests

theorem simultaneous_cone_statistic {m k : ℕ}
    (V : Fin k → Space m) (z y : Space m) (collapsed : Fin k → Space m)
    (hy : minimizesResidual (fitCone V none) z y)
    (hc : ∀ i, minimizesResidual (fitCone V (some i)) z (collapsed i)) :
    ∀ i, collapseStatistic V z i = ‖y‖ ^ 2 - ‖collapsed i‖ ^ 2 := by
  sorry

theorem stabilization_of_positive_nuisance {k : ℕ}
    (β : Fin k → ℝ) (hβ : ∀ i, 0 < β i)
    (u : ℕ → Fin k → ℝ) (M : ℝ) (hu : ∀ n i, |u n i| ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, 0 < (n : ℝ) * β i + u n i := by
  sorry

theorem five_taxon_gram (t : ℝ) (ht : 0 < t) (a : Fin 2 → Fin 5 → ℝ)
    (normalEquations : ∀ k i, weightedInner t (adjustedColumn a k) (pendant i) = 0) :
    ∀ i j : Fin 2,
      weightedInner t (adjustedColumn a i) (adjustedColumn a j) =
        2 / (3 * (t + 2)) * (if i = j then 5 * t + 4 else 4 - t) := by
  sorry

theorem acute_angular_suprema (θ : ℝ) (hθ : 0 < θ) (hacute : θ < Real.pi / 2) :
    sSup (firstGap θ '' angularSupport θ) = Real.sin θ ∧
    sSup (secondGap θ '' angularSupport θ) = Real.sin θ ∧
    sSup ((fun φ => min (firstGap θ φ) (secondGap θ φ)) '' angularSupport θ) =
      (Real.sin (θ / 2)) ^ 2 := by
  sorry

theorem acute_sidak_failure (θ : ℝ) (hθ : 0 < θ) (hacute : θ < Real.pi / 2) :
    ∃ c₀ : ℝ, ∀ c > c₀,
      jointExceedance θ c < (marginalTail θ c) ^ 2 ∧
      2 * marginalTail θ c - (marginalTail θ c) ^ 2 < maximumTail θ c := by
  sorry

theorem five_percent_certificate :
    let θ := Real.arccos (1 / 3)
    marginalTail θ (81 / 25) < 253 / 10000 ∧
      628 / 12500 < maximumTail θ (81 / 25) ∧
      253 / 10000 < 1 - Real.sqrt (95 / 100) := by
  sorry

theorem obtuse_nominal_failure (θ : ℝ)
    (hθ : Real.pi / 2 < θ) (hπ : θ < Real.pi) :
    ∃ c₀ : ℝ, ∀ c > c₀,
      2 * chiSquareOneTail c - (chiSquareOneTail c) ^ 2 < maximumTail θ c := by
  sorry

theorem strong_signed_max {k : ℕ} (μ : Measure (Fin k → ℝ))
    (I : Set (Fin k)) (c : ℝ) (α : ENNReal)
    (hfull : μ (exceeds Set.univ c) ≤ α) :
    μ (exceeds I c) ≤ α := by
  sorry

end BranchTestsChallenge
