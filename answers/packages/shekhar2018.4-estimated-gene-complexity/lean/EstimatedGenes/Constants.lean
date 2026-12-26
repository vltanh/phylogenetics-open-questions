import EstimatedGenes.Defs

namespace EstimatedGenes

open Finset

/-- The telescoping product in Corollary 7, with n=N+2. -/
theorem moment_product_telescope (N : ℕ) :
    (∏ j ∈ range N, (((j : ℝ) + 3) * ((j : ℝ) + 2)) /
      (((j : ℝ) + 1) * ((j : ℝ) + 4))) =
      3 * ((N : ℝ) + 1) / ((N : ℝ) + 3) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [prod_range_succ, ih]
      simp only [Nat.cast_add, Nat.cast_one]
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (N : ℝ) + 4 ≠ 0 := by positivity
      have h4' : (N : ℝ) + 1 + 3 ≠ 0 := by positivity
      field_simp [h1, h3, h4, h4']
      ring

theorem moment_product_lt_three (N : ℕ) :
    (∏ j ∈ range N, (((j : ℝ) + 3) * ((j : ℝ) + 2)) /
      (((j : ℝ) + 1) * ((j : ℝ) + 4))) < 3 := by
  rw [moment_product_telescope]
  apply (div_lt_iff₀ (by positivity : 0 < (N : ℝ) + 3)).mpr
  linarith

theorem moment_factor_compare (r a : ℝ) (hr : 1 < r) (ha : a ≤ 1) :
    r / (r - a) ≤ r / (r - 1) := by
  apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

end EstimatedGenes
