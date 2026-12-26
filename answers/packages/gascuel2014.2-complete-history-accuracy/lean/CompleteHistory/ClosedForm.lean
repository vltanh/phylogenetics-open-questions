import CompleteHistory.Asymptotics

namespace CompleteHistory
noncomputable section

private theorem power_recurrence (a b r : ℝ) (hr : r ^ 2 = a * r + b) (k : ℕ) :
    r ^ (k + 2) = a * r ^ (k + 1) + b * r ^ k := by
  calc
    r ^ (k + 2) = r ^ k * r ^ 2 := pow_add r k 2
    _ = r ^ k * (a * r + b) := by rw [hr]
    _ = a * r ^ (k + 1) + b * r ^ k := by rw [pow_succ]; ring

/-- The second root is `coeffA p - root p`; the denominator is strictly positive. -/
theorem accuracy_closed_form (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : ℕ) :
    accuracy p k =
      ((1 - p) - (coeffA p - root p)) / (2 * root p - coeffA p) * root p ^ k +
      (root p - (1 - p)) / (2 * root p - coeffA p) * (coeffA p - root p) ^ k := by
  have hr := root_characteristic p hp hp1
  have hb := root_bounds p hp hp1
  have hq : 0 < 1 - p := by linarith
  have ha : coeffA p ≤ 1 - p := by
    unfold coeffA
    nlinarith [mul_nonneg hp (show 0 ≤ 1 - p by linarith)]
  have hd : 2 * root p - coeffA p ≠ 0 := by nlinarith [hb.1]
  have hs : (coeffA p - root p) ^ 2 =
      coeffA p * (coeffA p - root p) + coeffB p := by nlinarith [hr]
  induction k using Nat.twoStepInduction with
  | zero => simp only [accuracy, pow_zero, mul_one]
            rw [← add_div, eq_div_iff hd]
            ring
  | one => simp only [accuracy, pow_one]
           rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
           ring
  | more k ih ih1 =>
      rw [accuracy, ih, ih1,
        power_recurrence (coeffA p) (coeffB p) (root p) hr k,
        power_recurrence (coeffA p) (coeffB p) (coeffA p - root p) hs k]
      ring

end
end CompleteHistory
