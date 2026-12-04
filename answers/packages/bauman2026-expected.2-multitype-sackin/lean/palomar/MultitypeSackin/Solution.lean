import MultitypeSackin.Defs

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace MultitypeSackinChallenge

open MultitypeSackin

/-- One step for the probability and each type's weighted depth total. -/
theorem exact_count_recursion (d steps : ℕ) (m : Model d) (i₀ : Fin d)
    (target : Count d) (z : Fin d) :
    countProbability m i₀ (steps+1) target =
      ∑ c ∈ countIndex d steps, ∑ i, ∑ j, ∑ k,
        if c i > 0 ∧ movedCount c i j k = target then
          weight m c i j k * countProbability m i₀ steps c else 0
    ∧
    weightedDepth m i₀ (steps+1) target z =
      ∑ c ∈ countIndex d steps, ∑ i, ∑ j, ∑ k,
        if c i > 0 ∧ movedCount c i j k = target then
          let b : ℝ := (if z = j then 1 else 0) + (if z = k then 1 else 0)
          weight m c i j k *
            (weightedDepth m i₀ steps c z + (b - if z = i then 1 else 0) *
                weightedDepth m i₀ steps c i / c i + b * countProbability m i₀ steps c)
        else 0 := by
  sorry

/-- The limiting coefficient is at least the equal-rates coefficient. -/
theorem perron_lower_bound (d : ℕ) (m : Model d) (P : Perron m)
    (connected : irreducible m) :
    2 ≤ coefficient P ∧ (coefficient P = 2 ↔ ∀ i j, m.rate i = m.rate j) := by
  sorry

/-- The normalized Sackin law at the exact leaf count. -/
theorem leading_limit (d : ℕ) (m : Model d) (P : Perron m)
    (connected : irreducible m) (i₀ : Fin d) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) (trees : ℕ → Ω → Population d) (law : RunLaw μ m i₀ trees) :
    (∀ᵐ ω ∂μ, Filter.Tendsto (fun n => normalizedSackin trees n ω)
      Filter.atTop (nhds (coefficient P))) ∧
    (∀ p : ℝ, 1 ≤ p → Filter.Tendsto
      (fun n => ∫ ω, |normalizedSackin trees n ω - coefficient P| ^ p ∂μ)
      Filter.atTop (nhds 0)) := by
  sorry

/-- The second-order term at fixed size converges almost surely. -/
theorem centered_limit (d : ℕ) (m : Model d) (P : Perron m)
    (connected : irreducible m) (i₀ : Fin d) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) (trees : ℕ → Ω → Population d) (law : RunLaw μ m i₀ trees) :
    ∀ᵐ ω ∂μ, ∃ L : ℝ, Filter.Tendsto
      (fun n => (sackin (trees n ω) : ℝ) / (n+1) - coefficient P * Real.log (n+1))
      Filter.atTop (nhds L) := by
  sorry

/-- The DCO scalar recurrence has a bounded second-order mean remainder. -/
theorem reset_correction (a : ℝ) (valid : -2 < a) :
    Summable (correctionSummand a) ∧
      ∃ B : ℝ, ∀ n ≥ 2, |
        (resetMeans a n).1 - 2 * n * (harmonic n - 1) - n * ∑' j, correctionSummand a j
      | ≤ B := by
  sorry

end MultitypeSackinChallenge
