import TailRate.Defs

open MeasureTheory Filter Set
open scoped BigOperators

namespace TailRate

theorem amplitude_pos (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    0 < amplitude lam x := by
  unfold amplitude
  positivity

/-- Paper Lemma 5(a): the Evans--Matsen mu and quadratic-form lam conventions agree. -/
theorem hwang_normalization (mu x : ℝ) (hmu : 0 < mu) (hx : 0 < x) :
    amplitude (mu ^ 2) x =
      (Real.sqrt (2 / Real.pi) * mu) / Real.sqrt x *
        Real.exp (-x / (2 * mu ^ 2)) := by
  unfold amplitude
  rw [show 2 * mu ^ 2 / Real.pi = (2 / Real.pi) * mu ^ 2 by ring]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) / Real.pi), Real.sqrt_sq hmu.le]

/-- Paper Lemma 5(b): scaling JKL's eigenvalues by two leaves its multiplier unchanged. -/
theorem spectral_factor_scale {n : ℕ} (lam c : ℝ) (w : Fin n → ℝ)
    (hlam : 0 < lam) (hc : 0 < c) (hw : ∀ i, w i < lam) :
    spectralFactor (c * lam) (fun i => c * w i) = spectralFactor lam w := by
  unfold spectralFactor
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_div_mul_left (w i) lam (ne_of_gt hc)]

/-- Paper Theorem 6(a): positive three-tip star branch lengths. -/
theorem star_depths_pos (lam eps : ℝ) (hlam : 0 < lam)
    (heps : 0 < eps) (heps1 : eps < 1) :
    ∀ i, 0 < starDepths lam eps i := by
  have hb : 0 < 1 - eps := sub_pos.mpr heps1
  have ha : 0 < 1 + eps / 2 := by linarith
  intro i
  fin_cases i <;> simp [starDepths] <;> positivity

/-- Paper Theorem 6(b): the star covariance is exactly this explicit matrix. -/
theorem centered_star_eq (lam eps : ℝ) :
    centeredStar lam eps = starMatrix lam eps := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredStar, centering, starDepths, starMatrix,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ] <;> ring

/-- Paper Theorem 6(c): its whole characteristic determinant, not merely two eigenpairs. -/
theorem star_characteristic (lam eps t : ℝ) :
    Matrix.det (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - centeredStar lam eps) =
      t * (t - lam) * (t - lam * (1 - eps)) := by
  rw [centered_star_eq, Matrix.det_fin_three]
  norm_num [starMatrix, Matrix.sub_apply, Matrix.smul_apply]
  <;> ring

/-- Paper Theorem 6(d): absorb the m*n=2 normalization for three pooled observations. -/
theorem physical_star_normalization (lam eps : ℝ) :
    (1/2 : ℝ) •
      (centering * Matrix.diagonal (fun i => 2 * starDepths lam eps i) * centering)
      = centeredStar lam eps := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centeredStar, centering, starDepths, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail,
      Matrix.smul_apply, Fin.sum_univ_succ] <;> ring

/-- Paper Theorem 7: at any threshold the leading approximation can exceed every
    probability by an arbitrarily large factor as the top spectral gap closes. -/
theorem rank_two_ratio_small (nu : Measure (ℝ × ℝ)) [IsProbabilityMeasure nu]
    (lam x delta : ℝ) (hlam : 0 < lam) (hx : 0 < x) (hdelta : 0 < delta) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      rankTwoTail nu lam eps x / rankTwoLeading lam eps x < delta := by
  let H := amplitude lam x
  have hH : 0 < H := amplitude_pos lam x hlam hx
  let s := min (1/2 : ℝ) (delta * H / 2)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hsHalf : s ≤ (1/2 : ℝ) := min_le_left _ _
  have hsDelta : s ≤ delta * H / 2 := min_le_right _ _
  refine ⟨s ^ 2, sq_pos_of_pos hs, ?_, ?_⟩
  · nlinarith
  · have hlead : rankTwoLeading lam (s ^ 2) x = H / s := by
      simp only [rankTwoLeading, Real.sqrt_sq hs.le, H]
    have hp : rankTwoTail nu lam (s ^ 2) x ≤ 1 := measureReal_le_one
    rw [hlead]
    have hleadpos : 0 < H / s := div_pos hH hs
    calc
      rankTwoTail nu lam (s ^ 2) x / (H / s) ≤ 1 / (H / s) :=
        div_le_div_of_nonneg_right hp hleadpos.le
      _ = s / H := by field_simp [ne_of_gt hH, ne_of_gt hs]
      _ ≤ delta / 2 := (div_le_iff₀ hH).2 (by nlinarith)
      _ < delta := by linarith

/-- Paper Corollary 8: no half-relative-error cutoff works uniformly over spectra. -/
theorem no_uniform_half_error (nu : Measure (ℝ × ℝ)) [IsProbabilityMeasure nu]
    (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 1 ∧
      (1/2 : ℝ) < |rankTwoTail nu lam eps x / rankTwoLeading lam eps x - 1| := by
  obtain ⟨eps, heps, heps1, hr⟩ :=
    rank_two_ratio_small nu lam x (1/2) hlam hx (by norm_num)
  refine ⟨eps, heps, heps1, ?_⟩
  have hneg : rankTwoTail nu lam eps x / rankTwoLeading lam eps x - 1 < 0 := by
    linarith
  rw [abs_of_neg hneg]
  linarith

end TailRate
