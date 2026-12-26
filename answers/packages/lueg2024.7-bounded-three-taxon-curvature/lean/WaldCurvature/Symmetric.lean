import WaldCurvature.Regularity

namespace WaldCurvature

theorem axis_transverse_decomposition (w : V) :
    axisPart w + transversePart w = squareNorm w := by
  simp [axisPart, transversePart, squareNorm, Fin.sum_univ_succ]
  ring

theorem axis_transverse_nonneg (w : V) :
    0 ≤ axisPart w ∧ 0 ≤ transversePart w := by
  constructor
  · exact div_nonneg (sq_nonneg _) (by norm_num)
  · exact div_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _)) (by norm_num)

private def symmetricInverseCore (r : ℝ) : M :=
  !![1+r,-r,-r; -r,1+r,-r; -r,-r,1+r]

private theorem inverse_equicorrelation (r : ℝ) (h₁ : 1-r ≠ 0) (h₂ : 2*r+1 ≠ 0) :
    inverseCorrelation (equicorrelation r) =
      ((1-r)*(2*r+1))⁻¹ • symmetricInverseCore r := by
  have hdet : delta (equicorrelation r) = (1-r)^2 * (2*r+1) := by
    simp [delta, equicorrelation]
    ring
  rw [inverseCorrelation, hdet]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [equicorrelation, symmetricInverseCore] <;>
    field_simp [h₁, h₂] <;> ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
theorem equicorrelation_tensors (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (w : V) :
    quadratic (gramMatrix (equicorrelation r)) w =
      axisGram r * axisPart w + transverseGram r * transversePart w ∧
    quadratic (curvatureMatrix (equicorrelation r)) w =
      lowerCurvature r * axisGram r * axisPart w +
      upperCurvature r * transverseGram r * transversePart w := by
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : r + 1 ≠ 0 := by linarith
  have h3 : 2*r + 1 ≠ 0 := by linarith
  have h4 : 2*r^2 + 1 ≠ 0 := by positivity
  have hr' : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hr1))
  have hp : 1-r^2 = (1-r)*(1+r) := by ring
  have hrs : 1-r^2 ≠ 0 := by
    rw [hp]
    exact mul_ne_zero hr' (by linarith)
  have hi := inverse_equicorrelation r hr' h3
  have hii : inverseCorrelation (squaredCoordinates (equicorrelation r)) =
      (((1-r)*(1+r))*(2*r^2+1))⁻¹ • symmetricInverseCore (r^2) := by
    change inverseCorrelation (equicorrelation (r^2)) = _
    simpa only [hp] using inverse_equicorrelation (r^2) hrs h4
  constructor
  · simp [quadratic, gramMatrix, bivectorMatrix, gram, metric, tangent, e,
      hi, symmetricInverseCore, axisGram, transverseGram, axisPart, transversePart,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
    field_simp [h1, h2, h3, h4, hr'] <;> ring
  · simp [quadratic, curvatureMatrix, bivectorMatrix, curvatureNumerator, normalInner,
      normalPair, dot, diagonal, tangent, e, hi, hii, symmetricInverseCore, axisGram,
      transverseGram, axisPart, transversePart, lowerCurvature, upperCurvature,
      Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    field_simp [h1, h2, h3, h4, hr'] <;> ring

theorem positive_gram_weights (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 < axisGram r ∧ 0 < transverseGram r := by
  have h1 : r-1 ≠ 0 := by linarith
  have ha : 0 < (r-1)^4 := by
    convert pow_pos (by linarith : 0 < 1-r) 4 using 1 <;> ring
  constructor <;> simp only [axisGram, transverseGram] <;> positivity

theorem curvature_gap (r : ℝ) (hr : 0 ≤ r) :
    upperCurvature r - lowerCurvature r =
      3*r*(2*r+1)*(3*r^4+2*r^3+2*r^2+1) /
        (2*(r+1)^3*(2*r^2+1)^2) := by
  have h1 : r+1 ≠ 0 := by linarith
  have h2 : 2*r^2+1 ≠ 0 := by positivity
  unfold upperCurvature lowerCurvature
  field_simp [h1, h2] <;> ring

theorem curvature_order (r : ℝ) (hr : 0 ≤ r) : lowerCurvature r ≤ upperCurvature r := by
  have h := curvature_gap r hr
  have hp : 0 ≤ 3*r*(2*r+1)*(3*r^4+2*r^3+2*r^2+1) /
      (2*(r+1)^3*(2*r^2+1)^2) := by positivity
  linarith

theorem equicorrelation_extrema (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (w : V) (hw : 0 < squareNorm w) :
    lowerCurvature r ≤ sectional (equicorrelation r) w ∧
    sectional (equicorrelation r) w ≤ upperCurvature r := by
  have h := equicorrelation_tensors r hr hr1 w
  have hp := positive_gram_weights r hr hr1
  have hwParts := axis_transverse_nonneg w
  have hwSum := axis_transverse_decomposition w
  have horder := curvature_order r hr
  have hA : 0 ≤ axisGram r * axisPart w := mul_nonneg hp.1.le hwParts.1
  have hB : 0 ≤ transverseGram r * transversePart w := mul_nonneg hp.2.le hwParts.2
  have hD : 0 < axisGram r * axisPart w + transverseGram r * transversePart w := by
    by_cases ha : 0 < axisPart w
    · exact add_pos_of_pos_of_nonneg (mul_pos hp.1 ha) hB
    · have hb : 0 < transversePart w := by linarith
      exact add_pos_of_nonneg_of_pos hA (mul_pos hp.2 hb)
  unfold sectional
  rw [h.1, h.2]
  constructor
  · apply (le_div_iff₀ hD).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr horder) hB]
  · apply (div_le_iff₀ hD).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr horder) hA]

theorem extrema_attained (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    sectional (equicorrelation r) ![1,-1,1] = lowerCurvature r ∧
    sectional (equicorrelation r) ![1,1,0] = upperCurvature r := by
  have hA := equicorrelation_tensors r hr hr1 ![1,-1,1]
  have hB := equicorrelation_tensors r hr hr1 ![1,1,0]
  have hp := positive_gram_weights r hr hr1
  constructor
  · unfold sectional
    rw [hA.1, hA.2]
    norm_num [axisPart, transversePart]
    field_simp [ne_of_gt hp.1] <;> ring
  · unfold sectional
    rw [hB.1, hB.2]
    norm_num [axisPart, transversePart]
    field_simp [ne_of_gt hp.2] <;> ring

private theorem rational_continuous_at_zero (p q : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (h0 : q 0 ≠ 0) :
    ContinuousAt (fun r : ℝ => p r / q r) 0 :=
  hp.continuousAt.div hq.continuousAt h0

private theorem limit_from_value (f : ℝ → ℝ) (hf : ContinuousAt f 0)
    {v : ℝ} (hv : f 0 = v) : Filter.Tendsto f (nhds 0) (nhds v) := by
  subst v
  exact hf

theorem extrema_limits :
    Filter.Tendsto lowerCurvature (nhds 0) (nhds (1/8)) ∧
    Filter.Tendsto upperCurvature (nhds 0) (nhds (1/8)) := by
  have hl : ContinuousAt lowerCurvature 0 := by
    unfold lowerCurvature
    apply rational_continuous_at_zero
    · fun_prop
    · fun_prop
    · norm_num
  have hu : ContinuousAt upperCurvature 0 := by
    unfold upperCurvature
    apply rational_continuous_at_zero
    · fun_prop
    · fun_prop
    · norm_num
  have hlo : lowerCurvature 0 = 1/8 := by norm_num [lowerCurvature]
  have hup : upperCurvature 0 = 1/8 := by norm_num [upperCurvature]
  constructor
  · exact limit_from_value lowerCurvature hl hlo
  · exact limit_from_value upperCurvature hu hup

end WaldCurvature
