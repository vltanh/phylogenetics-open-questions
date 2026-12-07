module

public import CPMultifurcating.Defs

public section

namespace CPMultifurcating

open scoped BigOperators

theorem extremizersAdmissible (k n : ℕ) (hk : 2≤k) (hn : 1≤n) : allowed k (balanced k n) ∧ leaves (balanced k n)=n ∧ allowed k (caterpillar n) ∧ leaves (caterpillar n)=n := by
  sorry

theorem unrestrictedStar (s : Scheme) (k n : ℕ) (hn : 1≤n) (h : n≤k) : Same (balanced k n) (star n) ∧ rank s k (star n)=n := by
  sorry

theorem binomialCost (k : ℕ) (t : Tree) (ha : allowed k t) : binomialSteps k t ≤ (2*leaves t-2)*k := by
  sorry

theorem noIntegerOrder : ¬∃ f : Tree → ℤ, ∀ t u, unaryFree t → unaryFree u → (ordinal t<ordinal u ↔ f t<f u) := by
  sorry

theorem ordinal_below_epsilon_zero (t : Tree) : ordinal t < epsilonZero := by
  sorry

theorem example_ranks_differ :
    rank .original 3 (caterpillar 3) = 5 ∧ rank .compressed 3 (caterpillar 3) = 4 := by
  sorry

end CPMultifurcating
