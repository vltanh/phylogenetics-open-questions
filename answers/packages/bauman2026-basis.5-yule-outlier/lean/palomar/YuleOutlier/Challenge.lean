module

public import YuleOutlier.Model

public section

namespace YuleOutlier

theorem constant_scores_are_potentials (n : ℕ) (_hn : 2 ≤ n)
    (w : ℕ → ℕ → ℝ) :
    (∃ c : ℝ, ∀ t ∈ shapes n, daughterScore w t = c) ↔
      ∃ g : ℕ → ℝ, g 1 = 0 ∧
        ∀ i j : ℕ, 0 < i → i ≤ j → i + j ≤ n →
          w i j = g (i + j) - g i - g j := by
  sorry

theorem truncated_toll_zero (k : ℕ) (hk : 2 ≤ k) (w : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (base : g 1 = 0)
    (potential : ∀ i j : ℕ, 0 < i → i ≤ j → i + j ≤ k + 2 →
      w i j = g (i + j) - g i - g j)
    (zeroLarge : ∀ i j, 0 < i → i ≤ j → k < i + j → w i j = 0) :
    ∀ i j, 0 < i → i ≤ j → i + j ≤ k → w i j = 0 := by
  sorry

theorem sum_shapes_fork (n : ℕ) (hn : 2 ≤ n) (f : Shape → ℝ) :
    (∑ t ∈ shapes n, f t) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ a ∈ shapes i, ∑ b ∈ shapes (n - i), f (.fork a b) := by
  sorry

theorem yule_normalizes (n : ℕ) (hn : 0 < n) : probability n (fun _ => True) = 1 := by
  sorry

theorem exact_root_expectation (n : ℕ) (hn : 2 ≤ n) (f : Shape → ℝ) :
    (∑ t ∈ shapes n, yuleMass t * f t) =
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ a ∈ shapes i, ∑ b ∈ shapes (n - i),
        yuleMass a * yuleMass b * f (.fork a b)) / ((n : ℝ) - 1) := by
  sorry

theorem variance_zero_iff_constant (n : ℕ) (hn : 0 < n) (f : Shape → ℝ) :
    (∑ t ∈ shapes n, yuleMass t * (f t - ∑ u ∈ shapes n, yuleMass u * f u) ^ 2) = 0 ↔
      ∃ c, ∀ t ∈ shapes n, f t = c := by
  sorry

theorem exact_upper_tail_valid (n : ℕ) (_hn : 0 < n) (q : Shape → ℝ)
    (alpha : ℝ) (ha : alpha ∈ Set.Icc 0 1) :
    probability n (fun t => upperTail n q t ≤ alpha) ≤ alpha := by
  sorry

end YuleOutlier
