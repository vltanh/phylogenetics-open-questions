import HillClimbingTrap.Defs

open scoped BigOperators
open HillClimbingTrap

namespace HillClimbingTrapChallenge

/-- Theorem 1, the nonnegative normal equations certify a global branch fit. -/
theorem nonnegative_fit (t : Topology) (d : Pair → ℝ) (x : Edge → ℝ)
    (hn : ∀ e, 0 ≤ x e) (hg : ∀ e, 0 ≤ halfGradient t d x e)
    (hc : ∀ e, x e * halfGradient t d x e = 0) :
    IsLeast (scoreSet t d) (loss t d x) := by
  sorry

/-- Theorem 1, exact zero fit at the generating tree. -/
theorem zero_fit :
    valid trueTree ∧ IsLeast (scoreSet trueTree trueDistances) 0 := by
  sorry

/-- Theorem 1, exact score at the starting tree. -/
theorem start_fit :
    valid startTree ∧
    IsLeast (scoreSet startTree trueDistances) (48231005201573500 / 184182684435983) := by
  sorry

/-- Theorem 1, all TBR neighbors have score above 519. -/
theorem every_tbr_worse (t : Topology) (ht : valid t) (hn : tbr startTree t) :
    ∀ r ∈ scoreSet t trueDistances, 519 < r := by
  sorry

/-- Theorem 1, the exact score for the best TBR neighbor. -/
theorem best_tbr_fit :
    valid bestNeighbor ∧ tbr startTree bestNeighbor ∧
    IsLeast (scoreSet bestNeighbor trueDistances) (7885746592899761800 / 15170664245794991) ∧
    ∀ t : Topology, valid t → tbr startTree t →
      ∀ r ∈ scoreSet t trueDistances, (7885746592899761800 / 15170664245794991 : ℝ) ≤ r := by
  sorry

/-- Theorem 2, improvement tests are robust to weighted error below three times
    the scale. The score distances have already been bounded using Lipschitz
    continuity of distance to the nonnegative branch-fit cones. -/
theorem robust_trap (scale error startTrue neighborTrue startObs neighborObs : ℝ)
    (hscale : 0 < scale) (herr : error < 3 * scale)
    (hs : startTrue ≤ scale * Real.sqrt 262) (hn : scale * Real.sqrt 519 ≤ neighborTrue)
    (hst : startObs ≤ startTrue + error) (hnt : neighborTrue - error ≤ neighborObs) :
    startObs < neighborObs := by
  sorry

/-- Theorem 3, the input-dependent bound on steepest BME SPR steps.
    The recurrence expresses the quantitative neighborhood gain for each move. -/
theorem bme_step_bound (n moves : ℕ) (L err ell : ℝ) (score : ℕ → ℝ)
    (hgap : 0 < ell - 3 * err)
    (hrange : score 0 - score moves ≤ (n : ℝ) * L / 2 + (n : ℝ) * err)
    (hsteps : ∀ j < moves, (ell - 3 * err) / 2 ≤ score j - score (j + 1)) :
    (moves : ℝ) ≤ (n : ℝ) * (L + 2 * err) / (ell - 3 * err) := by
  sorry

end HillClimbingTrapChallenge
