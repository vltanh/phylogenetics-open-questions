module

public import ClockJC.Defs

public section

namespace ClockJC

open scoped BigOperators

theorem site_probability (x y : ℝ) (a b c : Fin 4) :
    scaledProbability x y (patternClass a b c) =
      64 * ∑ z : Fin 4, transition x z a * transition x z b * transition y z c / 4 := by
  sorry

theorem probability_nonnegative (x y : ℝ) (h : triangle x y) :
    ∀ i, 0 ≤ scaledProbability x y i := by
  sorry

theorem probability_positive (x y : ℝ) (hx : 0 < x ∧ x < 1) (hy : 0 ≤ y ∧ y ≤ x) :
    ∀ i, 0 < scaledProbability x y i := by
  sorry

theorem smaller_cherry_strictly_worse (n : Weights) (shift : ℕ) (x y : ℝ)
    (ht : triangle x y) (hr : y < x) (hshift : 0 < shift ∧ shift ≤ n 2)
    (hpos : 0 < likelihood n x y) :
    likelihood n x y < likelihood ![n 0, n 1 + shift, n 2 - shift, n 3] x y := by
  sorry

theorem real_slice_threshold (a b s d m : ℝ) :
    (∃ x y, interior x y ∧ m < realLogLikelihood a b (s-b) d x y) ↔
      starThreshold a s d m < (b : EReal) := by
  sorry

theorem inward_star_derivative (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun e : ℝ => logLikelihood n (s+e) (s-2*e)) 0 =
      4*s*(3 * (n 1 : ℝ) - (n 1 : ℝ) - (n 2 : ℝ)) / scaledProbability s s 1 := by
  sorry

theorem interior_star_improvement (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hc : n 1 + n 2 < 3 * n 1) :
    ∃ x y, interior x y ∧ likelihood n s s < likelihood n x y := by
  sorry

theorem saturated_star_sufficient (n : Weights)
    (ha : 16 * n 0 ≤ total n)
    (hb : 4 * (n 0 + n 1) ≤ total n)
    (ho : 4 * (2 * n 0 + n 2) ≤ 2 * total n) :
    GlobalOptimum n 0 0 := by
  sorry

theorem fiber_strict_concavity (n : Weights) (hN : 0 < total n)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Set.Icc 0 x) (logLikelihood n x) := by
  sorry

end ClockJC
