import CompleteHistory.Enumeration

namespace CompleteHistory
open scoped BigOperators
noncomputable section

theorem scaled_score_recurrence (p : ℝ) (hp : 1 - p ≠ 0) (k : ℕ) :
    (1 - p) ^ (2 * (k + 2)) / 2 * scorePolynomial (p / (1 - p)) (k + 3) =
      coeffA p * ((1 - p) ^ (2 * (k + 1)) / 2 *
        scorePolynomial (p / (1 - p)) (k + 2)) +
      coeffB p * ((1 - p) ^ (2 * k) / 2 *
        scorePolynomial (p / (1 - p)) (k + 1)) := by
  have hrec := scorePolynomial_recurrence (p / (1 - p)) (k + 1)
  have hqt : (1 - p) * (p / (1 - p)) = p := by field_simp [hp] <;> ring
  have he2 : 2 * (k + 2) = 2 * k + 4 := by omega
  have he1 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [show k + 3 = (k + 1) + 2 by omega, hrec]
  simp only [he2, he1, pow_add, coeffA, coeffB]
  have hqt4 : (1 - p) ^ 4 * (p / (1 - p)) = p * (1 - p) ^ 3 := by
    calc
      (1 - p) ^ 4 * (p / (1 - p)) = (1 - p) ^ 3 * ((1 - p) * (p / (1 - p))) := by ring
      _ = p * (1 - p) ^ 3 := by rw [hqt]; ring
  calc
    _ = (1 - p) ^ 2 * ((1 - p) ^ (2 * k) * (1 - p) ^ 2 / 2 *
          scorePolynomial (p / (1 - p)) (k + 2)) +
        ((1 - p) ^ 4 * (p / (1 - p))) * (1 - p) ^ (2 * k) *
          scorePolynomial (p / (1 - p)) (k + 1) := by ring
    _ = _ := by rw [hqt4]; ring

theorem accuracy_score_formula (p : ℝ) (hp : 1 - p ≠ 0) (k : ℕ) :
    accuracy p k = (1 - p) ^ (2 * k) / 2 * scorePolynomial (p / (1 - p)) (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [accuracy, (scorePolynomial_base (p / (1 - p))).1]
  | one =>
      rw [accuracy, show 1 + 1 = 2 by omega, (scorePolynomial_base (p / (1 - p))).2]
      norm_num
      field_simp [hp]
      <;> ring
  | more k ih ih1 =>
      rw [accuracy, ih, ih1]
      exact (scaled_score_recurrence p hp k).symm

theorem bayesValue_eq_accuracy (p : ℝ) (hp : 1 - p ≠ 0) (T : Tree) :
    bayesValue p T = accuracy p (leaves T - 1) := by
  classical
  have hn := leaves_positive T
  have hn1 : leaves T - 1 + 1 = leaves T := by omega
  unfold bayesValue
  simp only [scoreMass]
  rw [← Finset.mul_sum, score_sum, edgeCount_eq, accuracy_score_formula p hp, hn1]

/-- Exact optimal accuracy for actual hidden-vertex assignments on every binary shape. -/
theorem complete_history_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (T : Tree) :
    (∀ decoder : (o : Obs T) → Ext T,
      success p T decoder ≤ accuracy p (leaves T - 1)) ∧
    ∃ decoder : (o : Obs T) → Ext T,
      success p T decoder = accuracy p (leaves T - 1) := by
  have hq : 1 - p ≠ 0 := by linarith
  rw [← bayesValue_eq_accuracy p hq T]
  exact decoder_optimal p hp0 hp1 T

theorem randomized_history_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (T : Tree) (weights : (o : Obs T) → Ext T → ℝ)
    (hnonneg : ∀ o h, 0 ≤ weights o h) (hnormal : ∀ o, ∑ h, weights o h = 1) :
    randomizedSuccess p T weights ≤ accuracy p (leaves T - 1) := by
  have hq : 1 - p ≠ 0 := by linarith
  rw [← bayesValue_eq_accuracy p hq T]
  exact randomized_optimal_bound p hp0 hp1 T weights hnonneg hnormal

theorem topology_independent (p : ℝ) (hp : 1 - p ≠ 0) (T U : Tree)
    (hn : leaves T = leaves U) : bayesValue p T = bayesValue p U := by
  rw [bayesValue_eq_accuracy p hp T, bayesValue_eq_accuracy p hp U, hn]

end
end CompleteHistory
