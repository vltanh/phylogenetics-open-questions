import BookMedian.Defs

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian
variable {E V : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp] theorem pairNorm_sq (x : E) (y : V) :
    pairNorm x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 (pair x y)

theorem pairNorm_nonneg (x : E) (y : V) : 0 ≤ pairNorm x y := norm_nonneg _

@[simp] theorem pairNorm_zero_right (x : E) : pairNorm x (0 : V) = ‖x‖ := by
  apply (sq_eq_sq₀ (pairNorm_nonneg _ _) (norm_nonneg _)).mp
  simp

@[simp] theorem pairNorm_neg_right (x : E) (y : V) : pairNorm x (-y) = pairNorm x y := by
  apply (sq_eq_sq₀ (pairNorm_nonneg _ _) (pairNorm_nonneg _ _)).mp
  simp

@[simp] theorem pairNorm_norm_right (x : E) (y : V) :
    pairNorm x (‖y‖ : ℝ) = pairNorm x y := by
  apply (sq_eq_sq₀ (pairNorm_nonneg _ _) (pairNorm_nonneg _ _)).mp
  simp [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]

theorem pairNorm_eq_zero_iff (x : E) (y : V) :
    pairNorm x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hsq := pairNorm_sq x y
    rw [h] at hsq
    have hx : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖y‖, norm_nonneg x]
    have hy : ‖y‖ = 0 := by nlinarith [sq_nonneg ‖x‖, norm_nonneg y]
    exact ⟨norm_eq_zero.mp hx, norm_eq_zero.mp hy⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem norm_support (z d : E) (hz : 0 < ‖z‖) :
    ‖z‖ + ⟪z, d⟫_ℝ / ‖z‖ ≤ ‖z + d‖ := by
  have h := real_inner_le_norm z (z + d)
  rw [inner_add_right, real_inner_self_eq_norm_sq] at h
  have hc : (⟪z, d⟫_ℝ / ‖z‖) * ‖z‖ = ⟪z, d⟫_ℝ :=
    div_mul_cancel₀ _ (ne_of_gt hz)
  apply (mul_le_mul_iff_left₀ hz).mp
  nlinarith

/-- Global second-order upper bound; no differentiability is assumed. -/
theorem norm_quadratic_upper (z d : E) (hz : 0 < ‖z‖) :
    ‖z + d‖ ≤ ‖z‖ + ⟪z, d⟫_ℝ / ‖z‖ + ‖d‖ ^ 2 / (2 * ‖z‖) := by
  have hsq := sq_nonneg (‖z + d‖ - ‖z‖)
  have hexpand := norm_add_sq_real z d
  have hc : (⟪z, d⟫_ℝ / ‖z‖) * ‖z‖ = ⟪z, d⟫_ℝ :=
    div_mul_cancel₀ _ (ne_of_gt hz)
  have hd : (‖d‖ ^ 2 / (2 * ‖z‖)) * (2 * ‖z‖) = ‖d‖ ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * ‖z‖ by positivity)).mp
  nlinarith

theorem pairNorm_support (x u : E) (y v : V) (h : 0 < pairNorm x y) :
    pairNorm x y + (⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ) / pairNorm x y ≤
      pairNorm (x + u) (y + v) := by
  simpa [pairNorm, pair, ← WithLp.toLp_add, WithLp.prod_inner_apply] using
    norm_support (pair x y) (pair u v) h

theorem pairNorm_quadratic_upper (x u : E) (y v : V) (h : 0 < pairNorm x y) :
    pairNorm (x + u) (y + v) ≤ pairNorm x y +
      (⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ) / pairNorm x y +
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / (2 * pairNorm x y) := by
  simpa [pairNorm, pair, ← WithLp.toLp_add, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2] using
    norm_quadratic_upper (pair x y) (pair u v) h

theorem pairNorm_mono_scalar (x : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    pairNorm x s ≤ pairNorm x t := by
  apply (sq_le_sq₀ (pairNorm_nonneg _ _) (pairNorm_nonneg _ _)).mp
  rw [pairNorm_sq, pairNorm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

theorem pairNorm_smul (x : E) (y : V) {t : ℝ} (ht : 0 ≤ t) :
    pairNorm (t • x) (t • y) = t * pairNorm x y := by
  change ‖t • pair x y‖ = t * ‖pair x y‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

end BookMedian
end
