import CriticalFitch.Invariant

namespace CriticalFitch

theorem theta_lower (n : ℕ) : (3 / 4 : ℝ) ≤ criticalTheta n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < ((n : ℝ) + 4) * (4 * (n : ℝ) + 19) := by positivity
  unfold criticalTheta
  rw [le_div_iff₀ hd]
  nlinarith

theorem theta_upper (n : ℕ) : criticalTheta n ≤ (75 / 76 : ℝ) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < ((n : ℝ) + 4) * (4 * (n : ℝ) + 19) := by positivity
  unfold criticalTheta
  rw [div_le_iff₀ hd]
  nlinarith [sq_nonneg (n : ℝ)]

theorem delta_bounds (n : ℕ) : 0 < criticalDelta n ∧ criticalDelta n ≤ 1 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < (n : ℝ) + 4 := by positivity
  constructor
  · exact div_pos zero_lt_one hd
  · unfold criticalDelta
    rw [div_le_iff₀ hd]
    linarith

theorem barrier_identity (n : ℕ) :
    criticalDelta n = criticalTheta n / 3 * criticalDelta (n + 1) *
      (4 - criticalDelta (n + 1)) := by
  have h4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have h5 : (n : ℝ) + 5 ≠ 0 := by positivity
  have h19 : 4 * (n : ℝ) + 19 ≠ 0 := by positivity
  simp only [criticalDelta, criticalTheta, Nat.cast_add, Nat.cast_one]
  have hcast : (n : ℝ) + 1 + 4 = (n : ℝ) + 5 := by ring
  rw [hcast]
  field_simp [h4, h5, h19]
  <;> ring

theorem critical_barrier : Barrier criticalTheta criticalDelta := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact ⟨theta_lower n, by linarith [theta_upper n]⟩
  · intro n
    exact ⟨(delta_bounds n).1.le, (delta_bounds n).2⟩
  · intro n
    exact (barrier_identity n).le

theorem theta_tail_bound (n : ℕ) :
    criticalTheta n ≤ (3 / 4 : ℝ) + criticalDelta n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4 : (n : ℝ) + 4 ≠ 0 := by positivity
  have hd : 0 < ((n : ℝ) + 4) * (4 * (n : ℝ) + 19) := by positivity
  unfold criticalTheta criticalDelta
  rw [div_le_iff₀ hd]
  have hcancel : ((3 / 4 : ℝ) + 1 / ((n : ℝ) + 4)) *
      (((n : ℝ) + 4) * (4 * (n : ℝ) + 19)) =
      (3 / 4 : ℝ) * (((n : ℝ) + 4) * (4 * (n : ℝ) + 19)) +
        (4 * (n : ℝ) + 19) := by
    field_simp [h4]
    <;> ring
  rw [hcancel]
  nlinarith

theorem probability_bounds (n : ℕ) :
    (1 / 152 : ℝ) ≤ substitutionProbability n ∧ substitutionProbability n ≤ 1 / 8 := by
  unfold substitutionProbability
  constructor <;> linarith [theta_lower n, theta_upper n]

end CriticalFitch
