module
public import SplitTolls.Results
public section

namespace SplitTollsChallenge
open SplitTolls
open scoped BigOperators

theorem number_of_insertions (t : Tree) :
    (insertions t).length = 2 * leaves t - 1 := SplitTolls.number_of_insertions t

theorem one_step (x : State) (hs : symmetric x.1) (t : Tree) :
    ((insertions t).map (observe x)).sum =
      (2 * (leaves t : ℚ) - 1) * observe x t + observe (op x) t := SplitTolls.one_step x hs t

theorem spectral_resolution (D : ℕ) (x : State) (hx : polynomialState D x) :
    polynomialState D (op x) ∧
    (∑ l ∈ Finset.range (bound D + 1), projection D l x) = x ∧
    ∀ l ≤ bound D, polynomialState D (projection D l x) ∧
      op (projection D l x) = (l : ℚ) • projection D l x := SplitTolls.spectral_resolution D x hx

theorem conditional_mean (D r : ℕ) (x : State) (hx : polynomialState D x) (t : Tree) :
    growMean (observe x) r t = ∑ l ∈ Finset.range (bound D + 1),
      multiplier (leaves t) r l * observe (projection D l x) t := SplitTolls.conditional_mean D r x hx t

theorem power_means (r : ℕ) :
    growMean (score (evenScore 2)) r .leaf =
      multiplier 1 r 2 / 2 - 3 * multiplier 1 r 4 / 2 + multiplier 1 r 5 ∧
    growMean (score (evenScore 4)) r .leaf =
      multiplier 1 r 2 / 2 - 6 * multiplier 1 r 4 + 5 * multiplier 1 r 5 / 2 +
      15 * multiplier 1 r 6 - 9 * multiplier 1 r 7 - 21 * multiplier 1 r 8 / 2 +
      15 * multiplier 1 r 9 / 2 := SplitTolls.power_means r

end SplitTollsChallenge
