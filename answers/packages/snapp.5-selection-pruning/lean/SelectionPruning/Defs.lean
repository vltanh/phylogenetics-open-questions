module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SelectionPruning

/-- A binomial sample likelihood at frequency x. -/
noncomputable def bernstein (n j : ℕ) (x : ℝ) : ℝ :=
  (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)

/-- The conditional refinement interval after retaining nonnegative likelihood mass. -/
noncomputable def conditioned (numerator denominator missingNumerator missingTotal : ℝ) : ℝ :=
  (numerator + missingNumerator) / (denominator + missingTotal)

end SelectionPruning
