import ToweringBudget.Defs

open scoped BigOperators
open ToweringBudget

namespace ToweringBudgetChallenge

/-- Sum Euclidean segment lengths before accumulating coordinate variation. -/
theorem norm_of_total_variations {Segment I : Type*} [Fintype Segment] [Fintype I]
    (variations : Segment → I → ℝ) :
    euclideanNorm (fun i => ∑ j : Segment, variations j i) ≤
      ∑ j : Segment, euclideanNorm (variations j) := by
  sorry

/-- The squared coordinate penalty for an observed visit to zero. -/
theorem union_weight_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a b variation : I → ℝ) (used : Finset I)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hUsed : ∀ i ∈ used, a i + b i ≤ variation i)
    (hUnused : ∀ i ∉ used, |a i - b i| ≤ variation i) :
    pendantBase a b + (∑ i ∈ used, pendantWeight a b i) ≤
      ∑ i : I, (variation i)^2 := by
  sorry

/-- A prefix using too much pendant budget rules out all its extensions. -/
theorem reject_every_extension {I : Type*} [DecidableEq I] (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (used complete : Finset I) (hExtend : used ⊆ complete) (slack : ℝ)
    (hReject : slack < (∑ i ∈ used, pendantWeight a b i)) :
    slack < ∑ i ∈ complete, pendantWeight a b i := by
  sorry

/-- First and last singleton operations, with any admissible middle motion. -/
theorem singleton_consolidation (r₁ r₂ h₁ h₂ h d : ℝ)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hh : 0 ≤ h)
    (hd : 0 ≤ d) (hTriangle : d ≤ h₁ + h + h₂) :
    Real.sqrt ((r₁ + r₂)^2 + d^2) ≤
      Real.sqrt (r₁^2 + h₁^2) + h + Real.sqrt (r₂^2 + h₂^2) := by
  sorry

end ToweringBudgetChallenge
