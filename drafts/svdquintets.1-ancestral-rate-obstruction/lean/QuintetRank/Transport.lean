import QuintetRank.Certificate

namespace QuintetRank

open scoped Kronecker

theorem row_pendant_ne_zero (ab : Pair) : rowPendant ab ≠ 0 := by
  rcases ab with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [rowPendant, rowPendantQ, pendant]

theorem col_pendant_ne_zero (cde : Triple) : colPendant cde ≠ 0 := by
  rcases cde with ⟨c, d, e⟩
  fin_cases c <;> fin_cases d <;> fin_cases e <;>
    norm_num [colPendant, colPendantQ, pendant]

theorem row_pendant_det_ne_zero : (Matrix.diagonal rowPendant).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun x _ => row_pendant_ne_zero x)

theorem col_pendant_det_ne_zero : (Matrix.diagonal colPendant).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun x _ => col_pendant_ne_zero x)

theorem actual_fourier_rank_sixteen : actualFourier.rank = 16 := by
  unfold actualFourier
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero (Matrix.diagonal colPendant) _
    col_pendant_det_ne_zero]
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero (Matrix.diagonal rowPendant) _
    row_pendant_det_ne_zero]
  exact reduced_flat_rank_sixteen

theorem walsh_det : walsh.det = 16 := by
  have h1 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h2 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h3 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  norm_num [walsh, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.submatrix, Fin.sum_univ_succ, h1, h2, h3]

theorem walsh_pair_det_ne_zero : walshPair.det ≠ 0 := by
  change (Matrix.kroneckerMap (· * ·) walsh walsh).det ≠ 0
  rw [Matrix.det_kronecker, walsh_det]
  norm_num

theorem walsh_triple_det_ne_zero : walshTriple.det ≠ 0 := by
  change (Matrix.kroneckerMap (· * ·) walsh walshPair).det ≠ 0
  rw [Matrix.det_kronecker]
  exact mul_ne_zero (pow_ne_zero _ (by rw [walsh_det]; norm_num))
    (pow_ne_zero _ walsh_pair_det_ne_zero)

theorem scaled_walsh_pair_det_ne_zero :
    (((1 / 1024 : ℝ) • walshPair)).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) walsh_pair_det_ne_zero

/-- The literal site-pattern flattening, not only its Fourier certificate. -/
theorem site_flattening_rank_sixteen : siteFlattening.rank = 16 := by
  unfold siteFlattening
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero walshTriple _ walsh_triple_det_ne_zero]
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero ((1 / 1024 : ℝ) • walshPair) _
    scaled_walsh_pair_det_ne_zero]
  exact actual_fourier_rank_sixteen

theorem site_flattening_not_rank_ten : ¬ siteFlattening.rank ≤ 10 := by
  rw [site_flattening_rank_sixteen]
  omega

/-- Nonzero leaf channels preserve any flattening rank. -/
theorem invertible_leaf_transport {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℝ) (L : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0) : (L * A * R).rank = A.rank := by
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero R _ hR,
    Matrix.rank_mul_eq_right_of_det_ne_zero L A hL]

end QuintetRank
