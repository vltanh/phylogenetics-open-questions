module
public import PDCoverage.Defs
public section

open Finset BigOperators

namespace PDCoverageChallenge
open PDCoverage

variable {Mark Edge : Type*} [DecidableEq Mark]

theorem avoid_probability (population banned : Finset Mark) (depth : ℕ) :
    average population depth (fun s => avoids s banned) =
      avoidProbability population depth banned := by
  sorry

theorem hit_probability (population : Finset Mark) (depth : ℕ)
    (required : List (Finset Mark)) :
    average population depth (fun s => hits s required) =
      hitProbability population depth required := by
  sorry

theorem pd_mean (population : Finset Mark) (depth : ℕ) (edges : Finset Edge)
    (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    average population depth (pd edges length required) =
      ∑ e ∈ edges, length e * hitProbability population depth (required e) := by
  sorry

theorem pd_second_moment (population : Finset Mark) (depth : ℕ) (edges : Finset Edge)
    (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    average population depth (fun s => (pd edges length required s) ^ 2) =
      ∑ e ∈ edges, ∑ f ∈ edges,
        length e * length f * hitProbability population depth (required e ++ required f) := by
  sorry

theorem held_out_coverage {Category : Type*} [DecidableEq Category] (population : Finset Mark)
    (category : Mark → Category) (depth : ℕ) :
    heldOutCoverage population category depth =
      1 - (∑ held ∈ population,
        (((population.card - (sameCategory population category held).card).choose depth : ℕ) : ℚ) /
          ((population.card - 1).choose depth : ℚ)) / (population.card : ℚ) := by
  sorry

theorem pd_variance (population : Finset Mark) (depth : ℕ) (feasible : depth ≤ population.card)
    (edges : Finset Edge) (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    let mean := ∑ e ∈ edges, length e * hitProbability population depth (required e)
    average population depth (fun s => (pd edges length required s - mean) ^ 2) =
      (∑ e ∈ edges, ∑ f ∈ edges,
        length e * length f * hitProbability population depth (required e ++ required f)) -
        mean ^ 2 := by
  sorry

theorem coverage_interpolation (low high target : ℚ) (h : low < high)
    (lo : low ≤ target) (hi : target ≤ high) :
    0 ≤ coverageWeight low high target ∧ coverageWeight low high target ≤ 1 ∧
      mix (coverageWeight low high target) low high = target := by
  sorry

theorem mixture_variance (t mean₀ mean₁ second₀ second₁ : ℚ) :
    mix t second₀ second₁ - (mix t mean₀ mean₁) ^ 2 =
      mix t (second₀ - mean₀ ^ 2) (second₁ - mean₁ ^ 2) +
        t * (1 - t) * (mean₁ - mean₀) ^ 2 := by
  sorry

end PDCoverageChallenge
