module

public import ExtremalCount.Defs

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace ExtremalCountChallenge

open ExtremalCount

/-- On rooted binary shapes, the Colless–Sackin difference is minus twice the smaller-child sum. -/
theorem score_difference (tree : Shape) :
    (tree.colless : ℤ) - tree.sackin = -2 * tree.smallerSum := by
  sorry

/-- The source's optimal smaller-child sum is the binary prefix popcount. -/
theorem binary_digit_score_max (n : ℕ) (hn : 0 < n) :
    bestScore n = binaryPrefixSum n := by
  sorry

/-- Theorem 1, the explicit finite multinomial sum over size multiplicities. -/
theorem nonrecursive_count (n : ℕ) (hn : 0 < n) :
    (extremalCount n : ℚ) = if isPower n then 1 else flowCount n := by
  sorry

/-- Root partitions for a fixed offset just above a dyadic point. -/
theorem upper_root_splits (k t : ℕ) (hk : 1 ≤ k) (ht : 0 < t)
    (h : t < 2 ^ (k - 1)) :
    splitSet (2 ^ k + t) = insert (2 ^ k, t)
      ((withZero t).image fun p => (2 ^ (k - 1) + p.1, 2 ^ (k - 1) + p.2)) := by
  sorry

/-- Root partitions for a fixed offset just below a dyadic point. -/
theorem lower_root_splits (k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t)
    (h : t ≤ 2 ^ (k - 2)) :
    splitSet (2 ^ k - t) =
      ((withZero t).image fun p => (2 ^ (k - 1) - p.2, 2 ^ (k - 1) - p.1)) := by
  sorry

/-- Theorem 2, exact polynomial degree on the upper ray. -/
theorem upper_dyadic_polynomial (t : ℕ) (ht : 0 < t) :
    ∃ q : Polynomial ℚ, q.natDegree = 2 * t - 1 ∧ 0 < q.leadingCoeff ∧
      ∀ k ≥ upperStart t, q.eval (k : ℚ) = (extremalCount (2 ^ k + t) : ℚ) := by
  sorry

/-- Theorem 2, exact polynomial degree on the lower ray. -/
theorem lower_dyadic_polynomial (t : ℕ) (ht : 0 < t) :
    ∃ q : Polynomial ℚ, q.natDegree = t - 1 ∧ 0 < q.leadingCoeff ∧
      ∀ k ≥ lowerStart t, q.eval (k : ℚ) = (extremalCount (2 ^ k - t) : ℚ) := by
  sorry

end ExtremalCountChallenge
