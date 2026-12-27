module

public import ExtremalCount.Defs

public section

namespace ExtremalCount

theorem shape_code_injective : Function.Injective Shape.code := by
  sorry

theorem shape_join_comm (a b : Shape) : a.join b = b.join a := by
  sorry

theorem score_difference (tree : Shape) :
    (tree.colless : ℤ) - tree.sackin = -2 * tree.smallerSum := by
  sorry

theorem equal_child_rule_weight (n : ℕ) :
    ((n : ℚ) ^ 2 + n) / 2 = ((n + 1).choose 2 : ℕ) := by
  sorry

theorem small_optimal_scores :
    (List.range 11).map bestScore = [0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15] := by
  sorry

theorem small_extremal_counts :
    (List.range 11).map extremalCount = [0, 1, 1, 1, 1, 2, 2, 1, 1, 3, 6] := by
  sorry

theorem ten_leaf_root_splits : splitSet 10 = {(8, 2), (6, 4), (5, 5)} := by
  sorry

theorem upper_dyadic_split_checks :
    ∀ k ∈ Finset.Icc 2 5, ∀ t ∈ Finset.Icc 1 4, t < 2 ^ (k - 1) →
      splitSet (2 ^ k + t) = insert (2 ^ k, t)
        ((withZero t).image fun p => (2 ^ (k - 1) + p.1, 2 ^ (k - 1) + p.2)) := by
  sorry

theorem lower_dyadic_split_checks :
    ∀ k ∈ Finset.Icc 2 5, ∀ t ∈ Finset.Icc 1 4, t ≤ 2 ^ (k - 2) →
      splitSet (2 ^ k - t) =
        ((withZero t).image fun p => (2 ^ (k - 1) - p.2, 2 ^ (k - 1) - p.1)) := by
  sorry

end ExtremalCount
