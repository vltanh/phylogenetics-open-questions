module
public import SplitTolls.Defs
@[expose] public section
namespace SplitTolls
open scoped BigOperators

/-- The source's open stem contributes one of the 2n−1 insertion positions. -/
theorem number_of_insertions (t : Tree) :
    (insertions t).length = 2 * leaves t - 1 := by
  sorry

/-- Theorem 1. Sum over all insertion positions, retaining multiplicities. -/
theorem one_step (x : State) (hs : symmetric x.1) (t : Tree) :
    ((insertions t).map (observe x)).sum =
      (2 * (leaves t : ℚ) - 1) * observe x t + observe (op x) t := by
  sorry

/-- Theorem 2. The filtered polynomial space is invariant and has a spectral decomposition. -/
theorem spectral_resolution (D : ℕ) (x : State) (hx : polynomialState D x) :
    polynomialState D (op x) ∧
    (∑ l ∈ Finset.range (bound D + 1), projection D l x) = x ∧
    ∀ l ≤ bound D, polynomialState D (projection D l x) ∧
      op (projection D l x) = (l : ℚ) • projection D l x := by
  sorry

/-- Theorem 2. The seed and the number of future insertions are arbitrary. -/
theorem conditional_mean (D r : ℕ) (x : State) (hx : polynomialState D x) (t : Tree) :
    growMean (observe x) r t = ∑ l ∈ Finset.range (bound D + 1),
      multiplier (leaves t) r l * observe (projection D l x) t := by
  sorry

/-- Corollary 3. Unconditional quadratic and quartic Colless-type scores. -/
theorem power_means (r : ℕ) :
    growMean (score (evenScore 2)) r .leaf =
      multiplier 1 r 2 / 2 - 3 * multiplier 1 r 4 / 2 + multiplier 1 r 5 ∧
    growMean (score (evenScore 4)) r .leaf =
      multiplier 1 r 2 / 2 - 6 * multiplier 1 r 4 + 5 * multiplier 1 r 5 / 2 +
      15 * multiplier 1 r 6 - 9 * multiplier 1 r 7 - 21 * multiplier 1 r 8 / 2 +
      15 * multiplier 1 r 9 / 2 := by
  sorry

end SplitTolls
