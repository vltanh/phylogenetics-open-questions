import WeightedCluster.Main

/-! The Challenge declarations, with exactly matching headers, proved from the library.
-/

namespace WeightedClusterChallenge
open WeightedCluster

/-- Lemma 1: P family validity. -/
theorem valid_P (k j : ℕ) (hj : j ≤ k) : Valid (P k j) := by
  exact WeightedCluster.valid_P k j hj

/-- Lemma 1: Q family validity. -/
theorem valid_Q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : Valid (Q k j) := by
  exact WeightedCluster.valid_Q k j hj hjk

/-- Lemma 1: H family validity. -/
theorem valid_H (k j : ℕ) (hj : j ≤ k) : Valid (H k j) := by
  exact WeightedCluster.valid_H k j hj

/-- Lemma 1: I family validity. -/
theorem valid_I (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) : Valid (I k j) := by
  exact WeightedCluster.valid_I k j hj hjk

/-- Lemma 1: common cherry in P. -/
theorem contains_P (k j : ℕ) (hj : j ≤ k) : Contains cherry (P k j) := by
  exact WeightedCluster.contains_P k j hj

/-- Lemma 1: common cherry in Q. -/
theorem contains_Q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    Contains cherry (Q k j) := by
  exact WeightedCluster.contains_Q k j hj hjk

/-- Lemma 2: explicit preserving path. -/
theorem preserving_walk (k : ℕ) :
    Walk (Contains cherry) (source k) (target k) k k := by
  exact WeightedCluster.preserving_walk k

/-- Lemma 3: explicit unrestricted shortcut. -/
theorem shortcut_walk (k : ℕ) :
    Walk Unrestricted (source k) (target k) (2 * k + 2) 0 := by
  exact WeightedCluster.shortcut_walk k

/-- Lemma 4: all-path move-count lower bounds. -/
theorem preserving_counts (k a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) : k ≤ a ∧ k ≤ b := by
  exact WeightedCluster.preserving_counts k a b p

/-- Lemma 4: cost lower bound. -/
theorem preserving_lower (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ + 1) ≤ cost ρ a b := by
  exact WeightedCluster.preserving_lower k ρ hρ a b p

/-- Lemma 4: exact preserving minimum. -/
theorem preserving_exact (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {w : ℝ | ∃ a b, Walk (Contains cherry) (source k) (target k) a b ∧
      w = cost ρ a b} ((k : ℝ) * (ρ + 1)) := by
  exact WeightedCluster.preserving_exact k ρ hρ

/-- Theorem 5: finite-k obstruction. -/
theorem obstruction_of_gap (k : ℕ) (ρ : ℝ) (hρ : 1 < ρ)
    (hk : 2 < (k : ℝ) * (ρ - 1)) : Obstruction ρ k := by
  exact WeightedCluster.obstruction_of_gap k ρ hρ hk

/-- Theorem 5: every rank weight above one. -/
theorem high_weight_cluster_failure (ρ : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ Obstruction ρ k := by
  exact WeightedCluster.high_weight_cluster_failure ρ hρ

/-- Corollary 6: additive penalty. -/
theorem additive_gap (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (k : ℝ) * (ρ - 1) - 2 ≤ cost ρ a b - cost ρ (2 * k + 2) 0 := by
  exact WeightedCluster.additive_gap k ρ hρ a b p

/-- Corollary 6: arbitrary prescribed penalty. -/
theorem arbitrarily_large_gap (ρ M : ℝ) (hρ : 1 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧
      Walk Unrestricted (source k) (target k) (2 * k + 2) 0 ∧
      ∀ a b, Walk (Contains cherry) (source k) (target k) a b →
        M < cost ρ a b - cost ρ (2 * k + 2) 0 := by
  exact WeightedCluster.arbitrarily_large_gap ρ M hρ

/-- Corollary 6: finite-k ratio bound. -/
theorem ratio_bound (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : ℕ)
    (p : Walk (Contains cherry) (source k) (target k) a b) :
    (ρ + 1) / 2 - (ρ + 1) / (2 * (k : ℝ) + 2) ≤
      cost ρ a b / (2 * (k : ℝ) + 2) := by
  exact WeightedCluster.ratio_bound k ρ hρ a b p

theorem unrestricted_counts (k a b : ℕ)
    (p : Walk Unrestricted (source k) (target k) a b) :
    k ≤ a ∧ (k ≤ b ∨ 2 * k + 2 ≤ a + b) := by
  exact WeightedCluster.unrestricted_counts k a b p

theorem unrestricted_exact (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {w : ℝ | ∃ a b, Walk Unrestricted (source k) (target k) a b ∧
      w = cost ρ a b} (min ((k : ℝ) * (ρ + 1)) (2 * (k : ℝ) + 2)) := by
  exact WeightedCluster.unrestricted_exact k ρ hρ

theorem obstruction_iff (k : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Obstruction ρ k ↔ 2 < (k : ℝ) * (ρ - 1) := by
  exact WeightedCluster.obstruction_iff k ρ hρ

end WeightedClusterChallenge
