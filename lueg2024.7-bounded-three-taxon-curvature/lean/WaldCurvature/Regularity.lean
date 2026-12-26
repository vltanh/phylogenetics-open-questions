import WaldCurvature.Algebra

open Filter
open scoped Topology

namespace WaldCurvature

theorem entryMass_nonneg (A : M) : 0 ≤ entryMass A := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem squareNorm_nonneg (w : V) : 0 ≤ squareNorm w := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coordinate_square_le (w : V) (i : Fin 3) : (w i)^2 ≤ squareNorm w := by
  exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)

theorem coordinate_product_le (w : V) (i j : Fin 3) :
    |w i * w j| ≤ squareNorm w := by
  rw [abs_mul]
  have hi := coordinate_square_le w i
  have hj := coordinate_square_le w j
  nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]

theorem quadratic_bound (A : M) (w : V) :
    |quadratic A w| ≤ entryMass A * squareNorm w := by
  calc
    |quadratic A w| ≤ ∑ i, |∑ j, A i j * (w i * w j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * (w i * w j)| := by
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |A i j| * |w i * w j| := by simp_rw [abs_mul]
    _ ≤ ∑ i, ∑ j, |A i j| * squareNorm w := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (coordinate_product_le w i j) (abs_nonneg _)
    _ = entryMass A * squareNorm w := by
      simp [entryMass, Finset.sum_mul]

theorem tensor_error_bounds (x w : V) :
    |quadratic (curvatureMatrix x) w - squareNorm w / 2| ≤
        tensorError x * squareNorm w ∧
    |quadratic (gramMatrix x) w - 4 * squareNorm w| ≤
        tensorError x * squareNorm w := by
  have hR := quadratic_bound (curvatureMatrix x - scalarIdentity (1/2)) w
  have hG := quadratic_bound (gramMatrix x - scalarIdentity 4) w
  rw [quadratic_sub, quadratic_scalar] at hR hG
  have hs := squareNorm_nonneg w
  have hRM := entryMass_nonneg (curvatureMatrix x - scalarIdentity (1/2))
  have hGM := entryMass_nonneg (gramMatrix x - scalarIdentity 4)
  unfold tensorError
  constructor
  · convert le_trans hR (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hGM) hs) using 1 <;> ring
  · exact le_trans hG (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hRM) hs)

/-- A denominator-separated estimate; it is uniform in the direction w. -/
theorem ratio_estimate (N D S η : ℝ) (hS : 0 < S) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hN : |N - S/2| ≤ η*S) (hD : |D - 4*S| ≤ η*S) :
    0 < D ∧ |N/D - 1/8| ≤ η := by
  have hNl := (abs_le.mp hN).1
  have hNu := (abs_le.mp hN).2
  have hDl := (abs_le.mp hD).1
  have hDu := (abs_le.mp hD).2
  have hηS : η*S ≤ S := by
    simpa using mul_le_mul_of_nonneg_right hη1 (le_of_lt hS)
  have hD3 : 3*S ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hdiff : |N - D/8| ≤ (9/8)*η*S := by
    apply abs_le.mpr
    constructor <;> linarith
  have hprod : (9/8)*η*S ≤ η*D := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hD3), mul_nonneg hη (le_of_lt hS)]
  refine ⟨hDpos, ?_⟩
  have hid : N/D - 1/8 = (N - D/8)/D := by field_simp [ne_of_gt hDpos] <;> ring
  rw [hid, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  exact hdiff.trans hprod

theorem error_controls_curvature (x w : V) (hw : 0 < squareNorm w)
    (he : tensorError x ≤ 1) :
    0 < quadratic (gramMatrix x) w ∧ |sectional x w - 1/8| ≤ tensorError x := by
  have h := tensor_error_bounds x w
  have hnon : 0 ≤ tensorError x := add_nonneg (entryMass_nonneg _) (entryMass_nonneg _)
  exact ratio_estimate _ _ _ _ hw hnon he h.1 h.2

@[fun_prop] theorem curvature_entries_continuous (i j : Fin 3) :
    ContinuousAt (fun x : V => curvatureMatrix x i j) 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [curvatureMatrix, bivectorMatrix, curvatureNumerator, normalInner, normalPair,
      dot, diagonal, tangent, e, inverseCorrelation, delta, squaredCoordinates,
      Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    fun_prop (disch := norm_num)

@[fun_prop] theorem gram_entries_continuous (i j : Fin 3) :
    ContinuousAt (fun x : V => gramMatrix x i j) 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix, bivectorMatrix, gram, metric, tangent, e, inverseCorrelation,
      delta, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    fun_prop (disch := norm_num)

theorem tensorError_continuous : ContinuousAt tensorError 0 := by
  simp only [tensorError, entryMass, Fin.sum_univ_succ, Pi.sub_apply]
  fun_prop

theorem tensorError_zero : tensorError 0 = 0 := by
  simp [tensorError, tensors_at_independence.1, tensors_at_independence.2, entryMass]

/-- Full uniform limit over all tangent two-planes, not only the symmetric path. -/
theorem uniform_eighth_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < quadratic (gramMatrix x) w ∧ |sectional x w - 1/8| < ε := by
  have hmin : tensorError 0 < min ε 1 := by
    rw [tensorError_zero]
    exact lt_min hε (by norm_num)
  filter_upwards [tensorError_continuous.eventually_lt continuousAt_const hmin] with x hx
  intro w hw
  have he1 : tensorError x ≤ 1 := le_of_lt (lt_of_lt_of_le hx (min_le_right _ _))
  have heε : tensorError x < ε := lt_of_lt_of_le hx (min_le_left _ _)
  have h := error_controls_curvature x w hw he1
  exact ⟨h.1, lt_of_le_of_lt h.2 heε⟩

theorem eventually_positive_bounded :
    ∀ᶠ x : V in 𝓝 0, ∀ w : V, 0 < squareNorm w →
      0 < sectional x w ∧ sectional x w < 1/4 := by
  filter_upwards [uniform_eighth_limit (1/8) (by norm_num)] with x hx
  intro w hw
  have h := (abs_lt.mp (hx w hw).2)
  constructor <;> linarith

end WaldCurvature
