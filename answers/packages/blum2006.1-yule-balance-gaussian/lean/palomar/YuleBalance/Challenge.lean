module

public import YuleBalance.Model

public section

namespace YuleBalance

open scoped BigOperators

open MeasureTheory

theorem positive_tree_probability (t : PlaneTree) : 0 < t.probability := by
  sorry

theorem fringe_replacement (c : Context) (a b : PlaneTree)
    (leaves : a.leaves = b.leaves) (height : a.height = b.height) :
    (c.fill a).leaves = (c.fill b).leaves ∧ (c.fill a).height = (c.fill b).height ∧
    ∀ j, (c.fill a).addToll (tolls j) - (c.fill b).addToll (tolls j) =
      a.addToll (tolls j) - b.addToll (tolls j) := by
  sorry

theorem replacement_sizes (i : Fin 6) :
    (replacements i).leaves = 8 ∧ (replacements i).height = 5 := by
  sorry

theorem replacement_scores (i : Fin 6) (j : Fin 5) :
    (replacements i).addToll (tolls j) = replacementScores i j := by
  sorry

theorem replacement_span (u : Fin 5 → ℝ)
    (constant : ∀ i : Fin 6, ∑ j, u j * (replacements i).addToll (tolls j) =
      ∑ j, u j * (replacements 0).addToll (tolls j)) : u = 0 := by
  sorry

theorem split_recurrence (u t : ℕ → ℝ) (uZero : u 0 = 0) (uOne : u 1 = 0)
    (tOne : t 1 = 0)
    (recurrence : ∀ n : ℕ, 2 ≤ n →
      u n = t n + 2 * (∑ i ∈ Finset.range n, u i) / ((n : ℝ) - 1)) (n : ℕ) (hn : 1 ≤ n) :
    u n = t n + 2 * (n : ℝ) * ∑ i ∈ Finset.range n, t i / ((i : ℝ) * (i + 1)) := by
  sorry

theorem split_contraction_integral :
    (∫ x in (0 : ℝ)..1, x ^ (3 / 2 : ℝ) + (1 - x) ^ (3 / 2 : ℝ)) = 4 / 5 := by
  sorry

theorem rate_derivative_full_rank (m : ℝ) (u : Fin 4 → ℝ)
    (zero : (![u 0, 2 * u 1, 2 * u 2 + 2 * u 3, -4 * m * u 1 - u 2, -u 3] :
      Fin 5 → ℝ) = 0) : u = 0 := by
  sorry

end YuleBalance
