module

public import AlphabetWord.Defs

public section

set_option warningAsError false

open AlphabetWord
open scoped BigOperators

namespace AlphabetWordChallenge

/-- The finite first-symbol coefficient polynomial determines the position
row entries for each output symbol. -/
theorem position_polynomial_injective (m : ℕ) (beta c q : ℝ) (posBeta : 0 < beta)
    (posExtinction : 0 < q) :
    Function.Injective (positionPolynomial m beta c q) := by
  sorry

/-- The similarity weights cancel across any full assignment. -/
theorem assignment_diagonal_cancellation {A : Type*} [Fintype A] (s : A → ℝ)
    (positive : ∀ i, 0 < s i) (k : A → A → ℝ) (perm : Equiv.Perm A) :
    (∏ i, diagonalConjugate s k (perm i) i) = ∏ i, k (perm i) i := by
  sorry

/-- The local two-by-two strict inequalities of a nonnegative positive
definite symmetric matrix force a unique diagonal product optimum. -/
theorem diagonal_product_strict {A : Type*} [Fintype A] (b : A → A → ℝ)
    (nonnegative : ∀ i j, 0 ≤ b i j) (diag : ∀ i, 0 < b i i)
    (strictMinor : ∀ i j, i ≠ j → (b i j)^2 < b i i * b j j)
    (perm : Equiv.Perm A) (moved : ∃ i, perm i ≠ i) :
    (∏ i, b (perm i) i) < ∏ i, b i i := by
  sorry

/-- Given a known nondegenerate refresh composition, only the correct symbol
has positive excess in its equal-input mixed transition row. -/
theorem equal_input_unique_excess {A : Type*} [DecidableEq A] (pi : A → ℝ)
    (rho : ℝ) (positive : 0 < rho) (nonnegative : ∀ b, 0 ≤ pi b)
    (belowOne : ∀ b, pi b < 1) (root observed : A) :
    pi observed < equalInputRow pi rho root observed ↔ root = observed := by
  sorry

end AlphabetWordChallenge
