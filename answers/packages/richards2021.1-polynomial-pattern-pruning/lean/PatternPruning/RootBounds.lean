import PatternPruning.Bridge

set_option autoImplicit false

namespace PatternPruning

open scoped BigOperators

/-- The actual finite ancestral recurrence stays in [0,1], including at
insufficient fuel. At sufficient fuel, Bridge proves its stability. -/
theorem rootMoment_bounds (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (fuel : ℕ) (s : Counts) :
    0 ≤ rootMoment c r fuel s ∧ rootMoment c r fuel s ≤ 1 := by
  induction fuel generalizing s with
  | zero =>
      by_cases hz : degree s = 0 <;> simp [rootMoment, hz]
  | succ fuel ih =>
      by_cases hz : degree s = 0
      · simp [rootMoment, hz]
      · have «hλ» := lambda_pos c r hc hr (degree s) (Nat.pos_of_ne_zero hz)
        have hnum : 0 ≤ ∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
            rootMoment c r fuel (rawMoves s a).2 := by
          apply Finset.sum_nonneg
          intro a _
          exact mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (ih _).1
        have hupper : (∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) *
            rootMoment c r fuel (rawMoves s a).2) ≤ lambda c r (degree s) := by
          calc
            _ ≤ ∑ a : Fin 6, c * ((rawMoves s a).1 : ℝ) := by
              apply Finset.sum_le_sum
              intro a _
              exact mul_le_of_le_one_right (mul_nonneg hc (Nat.cast_nonneg _)) (ih _).2
            _ = c * ((degree s).choose 2 : ℝ) := by
              rw [← Finset.mul_sum, sum_move_weights]
            _ ≤ lambda c r (degree s) := by
              exact le_add_of_nonneg_right (mul_nonneg hr.le (Nat.cast_nonneg _))
        simp only [rootMoment, if_neg hz]
        exact ⟨div_nonneg hnum «hλ».le, (div_le_one «hλ»).mpr hupper⟩

end PatternPruning
