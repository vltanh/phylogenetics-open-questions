module

public import ExtremalCount.Defs
import all ExtremalCount.Defs

public section

namespace ExtremalCount

/-- The encoding determines the two ordered branches recursively. -/
theorem shape_code_injective : Function.Injective Shape.code := by
  intro tree
  induction tree with
  | leaf =>
    intro other same
    cases other
    · rfl
    · simp [Shape.code] at same
  | fork left right leftIH rightIH =>
    intro other same
    cases other with
    | leaf => simp [Shape.code] at same
    | fork a b =>
      have components := Nat.pair_eq_pair.mp
        (Nat.add_right_cancel (show Nat.pair left.code right.code + 1 =
          Nat.pair a.code b.code + 1 from same))
      rw [leftIH components.1, rightIH components.2]

/-- Sorting the two child encodings gives an unordered join. -/
theorem shape_join_comm (a b : Shape) : a.join b = b.join a := by
  unfold Shape.join
  rcases lt_trichotomy a.code b.code with smaller | same | larger
  · simp [smaller.le, not_le.mpr smaller]
  · obtain rfl := shape_code_injective same
    rfl
  · simp [larger.le, not_le.mpr larger]

/-- The Colless minus Sackin difference is minus twice the sum of smaller-child sizes. -/
theorem score_difference (tree : Shape) :
    (tree.colless : ℤ) - tree.sackin = -2 * tree.smallerSum := by
  induction tree with
  | leaf => simp [Shape.colless, Shape.sackin, Shape.smallerSum]
  | fork a b ha hb =>
    have ordered : min a.leaves b.leaves ≤ max a.leaves b.leaves :=
      (min_le_left _ _).trans (le_max_left _ _)
    have total : max a.leaves b.leaves + min a.leaves b.leaves = a.leaves + b.leaves :=
      max_add_min _ _
    simp only [Shape.colless, Shape.sackin, Shape.smallerSum, Nat.cast_add,
      Nat.cast_sub ordered]
    omega

/-- The identity and swap contributions count unordered pairs with repetitions. -/
theorem equal_child_rule_weight (n : ℕ) :
    ((n : ℚ) ^ 2 + n) / 2 = ((n + 1).choose 2 : ℕ) := by
  rw [Nat.cast_choose_two]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small_optimal_scores :
    (List.range 11).map bestScore = [0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small_extremal_counts :
    (List.range 11).map extremalCount = [0, 1, 1, 1, 1, 2, 2, 1, 1, 3, 6] := by
  decide +kernel

theorem ten_leaf_root_splits : splitSet 10 = {(8, 2), (6, 4), (5, 5)} := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem upper_dyadic_split_checks :
    ∀ k ∈ Finset.Icc 2 5, ∀ t ∈ Finset.Icc 1 4, t < 2 ^ (k - 1) →
      splitSet (2 ^ k + t) = insert (2 ^ k, t)
        ((withZero t).image fun p => (2 ^ (k - 1) + p.1, 2 ^ (k - 1) + p.2)) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem lower_dyadic_split_checks :
    ∀ k ∈ Finset.Icc 2 5, ∀ t ∈ Finset.Icc 1 4, t ≤ 2 ^ (k - 2) →
      splitSet (2 ^ k - t) =
        ((withZero t).image fun p => (2 ^ (k - 1) - p.2, 2 ^ (k - 1) - p.1)) := by
  decide +kernel

end ExtremalCount
