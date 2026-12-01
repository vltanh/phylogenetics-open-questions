import RateCurvature.Calculus

namespace RateCurvature

noncomputable section

theorem curvature_completed_square (a b β z : ℝ) :
    curvaturePolynomial a b β z =
      (b * z - a) ^ 2 + (4 * a * b - β * (b - a) ^ 2) * z := by
  unfold curvaturePolynomial
  ring

theorem curvature_nonneg_of_threshold {a b β z : ℝ}
    (h : β * (b - a) ^ 2 ≤ 4 * a * b) (hz : 0 ≤ z) :
    0 ≤ curvaturePolynomial a b β z := by
  rw [curvature_completed_square]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) hz)

theorem curvature_positive_of_strict_threshold {a b β z : ℝ}
    (h : β * (b - a) ^ 2 < 4 * a * b) (hz : 0 < z) :
    0 < curvaturePolynomial a b β z := by
  rw [curvature_completed_square]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr h) hz)

theorem curvature_zero_at_threshold {a b β z : ℝ}
    (h : β * (b - a) ^ 2 = 4 * a * b) :
    curvaturePolynomial a b β z = 0 ↔ b * z = a := by
  rw [curvature_completed_square, h]
  simp [sub_eq_zero]

theorem discriminant_pos_of_threshold {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) : 0 < discriminant a b β := by
  have hab : 0 < a * b := mul_pos ha hb
  have h₁ : 0 < β * (b - a) ^ 2 - 4 * a * b := by linarith
  have h₂ : 0 < β * (b - a) ^ 2 := by nlinarith
  have hm := mul_pos h₁ h₂
  unfold discriminant rootCenter
  nlinarith

theorem roots_ordered {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) :
    0 < lowerRoot a b β ∧ lowerRoot a b β < upperRoot a b β := by
  have hD := discriminant_pos_of_threshold ha hb h
  have hs := Real.sqrt_pos.2 hD
  have hs² := Real.sq_sqrt hD.le
  have hK : 0 < rootCenter a b β := by
    unfold rootCenter
    have hab := mul_pos ha hb
    nlinarith
  have hprod := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hsmall : Real.sqrt (discriminant a b β) < rootCenter a b β := by
    apply (sq_lt_sq₀ hs.le hK.le).mp
    rw [hs²]
    unfold discriminant
    nlinarith
  constructor
  · unfold lowerRoot
    exact div_pos (sub_pos.mpr hsmall) (by positivity)
  · unfold lowerRoot upperRoot
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * b ^ 2)).2
    linarith

theorem curvature_factor {a b β : ℝ} (hb : b ≠ 0)
    (hD : 0 ≤ discriminant a b β) (z : ℝ) :
    curvaturePolynomial a b β z =
      b ^ 2 * ((z - lowerRoot a b β) * (z - upperRoot a b β)) := by
  have he (K s : ℝ) :
      b ^ 2 * ((z - (K - s) / (2 * b ^ 2)) * (z - (K + s) / (2 * b ^ 2))) =
        b ^ 2 * z ^ 2 - K * z + (K ^ 2 - s ^ 2) / (4 * b ^ 2) := by
    field_simp [hb]
    ring
  unfold lowerRoot upperRoot
  rw [he, Real.sq_sqrt hD]
  unfold curvaturePolynomial discriminant rootCenter
  field_simp [hb]
  ring

theorem curvature_negative_iff_between {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) (z : ℝ) :
    curvaturePolynomial a b β z < 0 ↔
      lowerRoot a b β < z ∧ z < upperRoot a b β := by
  have hD := discriminant_pos_of_threshold ha hb h
  have hlo := (roots_ordered ha hb h).2
  rw [curvature_factor (ne_of_gt hb) hD.le z]
  rw [positive_mul_negative_iff (sq_pos_of_pos hb)]
  constructor
  · intro hn
    rcases mul_neg_iff.mp hn with h₁ | h₂
    · constructor <;> linarith
    · exfalso
      nlinarith
  · rintro ⟨hl, hu⟩
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hu)

theorem curvature_zero_iff_roots {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) (z : ℝ) :
    curvaturePolynomial a b β z = 0 ↔ z = lowerRoot a b β ∨ z = upperRoot a b β := by
  rw [curvature_factor (ne_of_gt hb) (discriminant_pos_of_threshold ha hb h).le z]
  simp [pow_ne_zero 2 (ne_of_gt hb), mul_eq_zero, sub_eq_zero]

theorem curvature_positive_iff_outside {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) (z : ℝ) :
    0 < curvaturePolynomial a b β z ↔ z < lowerRoot a b β ∨ upperRoot a b β < z := by
  have hlo := (roots_ordered ha hb h).2
  rw [curvature_factor (ne_of_gt hb) (discriminant_pos_of_threshold ha hb h).le z]
  rw [mul_pos_iff_of_pos_left (sq_pos_of_pos hb)]
  constructor
  · intro hp
    rcases mul_pos_iff.mp hp with h₁ | h₂
    · right
      linarith
    · left
      linarith
  · rintro (hz | hz)
    · apply mul_pos_of_neg_of_neg <;> linarith
    · apply mul_pos <;> linarith

theorem zero_rate_curvature (b β z : ℝ) :
    curvaturePolynomial 0 b β z = b ^ 2 * z * (z - β) := by
  unfold curvaturePolynomial
  ring

theorem zero_rate_negative_iff {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (β : ℝ) :
    curvaturePolynomial 0 b β z < 0 ↔ z < β := by
  rw [zero_rate_curvature, positive_mul_negative_iff (mul_pos (sq_pos_of_pos hb) hz)]
  exact sub_neg

theorem zero_rate_zero_iff {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (β : ℝ) :
    curvaturePolynomial 0 b β z = 0 ↔ z = β := by
  rw [zero_rate_curvature]
  simp [pow_ne_zero 2 (ne_of_gt hb), ne_of_gt hz, sub_eq_zero]

theorem zero_rate_positive_iff {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (β : ℝ) :
    0 < curvaturePolynomial 0 b β z ↔ β < z := by
  rw [zero_rate_curvature, mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos hb) hz)]
  exact sub_pos

theorem rational_witness_values :
    (∀ z : ℝ, curvaturePolynomial (1 / 10) 2 1 z = (1 - 321 * z + 400 * z ^ 2) / 100) ∧
    curvaturePolynomial (1 / 10) 2 1 (9 / 10) = 361 / 1000 ∧
    curvaturePolynomial (1 / 10) 2 1 (1 / 10) = -271 / 1000 ∧
    curvaturePolynomial (1 / 10) 2 1 (1 / 1000) = 3397 / 500000 := by
  constructor
  · intro z
    unfold curvaturePolynomial
    ring
  · norm_num [curvaturePolynomial]

theorem rational_witness :
    (10 / 19 : ℝ) * (1 / 10) + (1 - 10 / 19) * 2 = 1 ∧
    0 < curvaturePolynomial (1 / 10) 2 1 (9 / 10) ∧
    curvaturePolynomial (1 / 10) 2 1 (1 / 10) < 0 ∧
    0 < curvaturePolynomial (1 / 10) 2 1 (1 / 1000) := by
  norm_num [curvaturePolynomial]

end
end RateCurvature
