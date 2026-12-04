import WeightedAMA.Challenge

noncomputable section

namespace WeightedAMA

variable {n m : ℕ}

theorem signed_pseudometric_iff (W : Weights n m) (leftSize : 2 ≤ n) (rightSize : 2 ≤ m) :
    PseudometricOn W ↔ Nonnegative W := by
  sorry

theorem singleton_left_metric_iff {m : ℕ} (W : Weights 1 m) (rightSize : 2 ≤ m) :
    MetricOn W ↔ SpokeMetric (Sum.elim (fun _ : Unit => W.left 0)
      (fun j => W.matchWeight (0,j) + W.right j)) := by
  sorry

theorem singleton_right_metric_iff {n : ℕ} (W : Weights n 1) (leftSize : 2 ≤ n) :
    MetricOn W ↔ SpokeMetric (Sum.elim (fun _ : Unit => W.right 0)
      (fun i => W.matchWeight (i,0) + W.left i)) := by
  sorry

theorem metric_one_one (W : Weights 1 1) :
    MetricOn W ↔ 0 < W.left 0 + W.right 0 + W.matchWeight (0,0) := by
  sorry

theorem separation_by_ordered_path (W : Weights n m) (weights : Nonnegative W)
    (leftSize : 0 < n) (rightSize : 0 < m) :
    ∃ p : List (Node n m), IncreasingPath p ∧
      (∀ q, IncreasingPath q → pathCost W p ≤ pathCost W q) ∧
      (∀ A B, Valid A → Valid B → A ≠ B → pathCost W p / 2 ≤ distance W A B) ∧
      ∃ A B, Valid A ∧ Valid B ∧ A ≠ B ∧ pathCost W p / 2 = distance W A B := by
  sorry

theorem left_ending_cost_recurrence (W : Weights n m) (i : Fin n) (j : Fin m) :
    endingCost W (.inr j) (.inl i) =
      {W.right j + W.matchWeight (i,j)} ∪
      {c | ∃ k : Fin n, k < i ∧
        ∃ previous ∈ endingCost W (.inl k) (.inr j), c = previous + W.matchWeight (i,j)} := by
  sorry

theorem right_ending_cost_recurrence (W : Weights n m) (i : Fin n) (j : Fin m) :
    endingCost W (.inl i) (.inr j) =
      {W.left i + W.matchWeight (i,j)} ∪
      {c | ∃ k : Fin m, k < j ∧
        ∃ previous ∈ endingCost W (.inr k) (.inl i), c = previous + W.matchWeight (i,j)} := by
  sorry

theorem metric_pos_of_all_paths (W : Weights n m) (weights : Nonnegative W) :
    MetricOn W ↔ ∀ p, IncreasingPath p → 0 < pathCost W p := by
  sorry

theorem agreement_constant_iff (W : Weights n m) :
    (∃ C : ℝ, ∀ A B, Valid A → Valid B → agreement W A B = C - distance W A B) ↔
      EndpointAdditive W := by
  sorry

theorem additive_separation (W : Weights n m) (weights : Nonnegative W)
    (additive : EndpointAdditive W) (i₀ : Fin n) (j₀ : Fin m)
    (leftLeast : ∀ i, W.left i₀ ≤ W.left i)
    (rightLeast : ∀ j, W.right j₀ ≤ W.right j) :
    (∀ A B, Valid A → Valid B → A ≠ B → W.left i₀ + W.right j₀ ≤ distance W A B) ∧
    distance W ∅ {(i₀,j₀)} = W.left i₀ + W.right j₀ := by
  sorry

theorem posterior_risk_order (W : Weights n m) (states : Finset (Matching n m))
    (p : Matching n m → ℝ) (normalized : (∑ B ∈ states, p B) = 1)
    (A B : Matching n m) (aValid : Valid A) (bValid : Valid B) :
    risk W states p A ≤ risk W states p B ↔
      gains W (rowMarginals states p) B ≤ gains W (rowMarginals states p) A := by
  sorry

theorem increasing_matching_last_step (A : Matching (n+1) (m+1)) (isValid : Valid A) :
    leftGap A (Fin.last n) ∨ rightGap A (Fin.last m) ∨ (Fin.last n, Fin.last m) ∈ A := by
  sorry

end WeightedAMA
