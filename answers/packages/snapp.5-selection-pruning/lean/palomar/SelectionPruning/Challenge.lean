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

open scoped BigOperators
open SelectionPruning

namespace SelectionPruningChallenge

/-- The split contraction used by the original SNAPP and capped Bernstein pruning. -/
theorem bernstein_product (n m i j : ℕ) (hi : i ≤ n) (hj : j ≤ m) (x : ℝ) :
    bernstein n i x * bernstein m j x =
      ((n.choose i : ℝ) * (m.choose j : ℝ) / ((n + m).choose (i + j) : ℝ)) *
        bernstein (n + m) (i + j) x := by
  sorry

/-- With exact likelihoods summing to one, unrepresented total mass bounds each error. -/
theorem retained_mass_error {Pattern : Type*} [Fintype Pattern] (truth retained : Pattern → ℝ)
    (hret : ∀ y, 0 ≤ retained y ∧ retained y ≤ truth y)
    (hnorm : ∑ y, truth y = 1) (y : Pattern) :
    retained y ≤ truth y ∧ truth y ≤ retained y + (1 - ∑ z, retained z) := by
  sorry

/-- Conditioning on a retained ascertainment event with unknown dropped mass. -/
theorem ascertainment_interval (numerator denominator missingNumerator missingTotal cap : ℝ)
    (hn : 0 ≤ numerator) (hnd : numerator ≤ denominator) (hd : 0 < denominator)
    (hmiss : 0 ≤ missingNumerator) (horder : missingNumerator ≤ missingTotal)
    (hcap : missingTotal ≤ cap) :
    numerator / (denominator + cap) ≤
      conditioned numerator denominator missingNumerator missingTotal ∧
    conditioned numerator denominator missingNumerator missingTotal ≤
      (numerator + cap) / (denominator + cap) := by
  sorry

end SelectionPruningChallenge
