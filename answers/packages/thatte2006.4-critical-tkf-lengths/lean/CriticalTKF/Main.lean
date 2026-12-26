import CriticalTKF.Moments

noncomputable section
open Set MeasureTheory

namespace CriticalTKF

theorem invariant_preserved {α : ℝ} (hα : 0 < α) (m v t : ℝ) :
    momentInvariant α (meanFlow α m t) (varianceFlow α m v t) =
      momentInvariant α m v := by
  simp only [momentInvariant, meanFlow, varianceFlow]
  field_simp [ne_of_gt hα]
  ring

theorem ancestor_mean_inverse {α : ℝ} (hα : 0 < α) {m : ℝ} (hm : 0 ≤ m)
    (C : ℝ) : ancestorMean α C (m ^ 2 / α + m + C) = m := by
  have hdisc : α ^ 2 + 4 * α * ((m ^ 2 / α + m + C) - C) = (2 * m + α) ^ 2 := by
    field_simp [ne_of_gt hα]
    ring
  rw [ancestorMean, hdisc, Real.sqrt_sq (by linarith : 0 ≤ 2 * m + α)]
  ring

theorem positive_immigration_pair {α : ℝ} (hα : 0 < α) (p : PairHistory) :
    let C := momentInvariant α (p.meanLeft α) (p.varianceLeft α)
    C = momentInvariant α p.rootMean p.rootVariance ∧
    ancestorMean α C (p.covariance α) = meanFlow α p.rootMean p.shared ∧
    pairDistance α C (p.meanLeft α) (p.meanRight α) (p.covariance α) =
      p.left + p.right := by
  dsimp only
  have hC : momentInvariant α (p.meanLeft α) (p.varianceLeft α) =
      momentInvariant α p.rootMean p.rootVariance :=
    invariant_preserved hα p.rootMean p.rootVariance (p.shared + p.left)
  have hm : 0 ≤ meanFlow α p.rootMean p.shared := by
    dsimp [meanFlow]
    exact add_nonneg p.rootMean_nonneg (mul_nonneg hα.le p.shared_nonneg)
  have hv : p.covariance α =
      (meanFlow α p.rootMean p.shared) ^ 2 / α + meanFlow α p.rootMean p.shared +
        momentInvariant α p.rootMean p.rootVariance := by
    have hi := invariant_preserved hα p.rootMean p.rootVariance p.shared
    dsimp [momentInvariant] at hi
    dsimp [PairHistory.covariance, momentInvariant]
    linarith
  have ha : ancestorMean α (momentInvariant α (p.meanLeft α) (p.varianceLeft α))
      (p.covariance α) = meanFlow α p.rootMean p.shared := by
    rw [hC, hv]
    exact ancestor_mean_inverse hα hm _
  refine ⟨hC, ha, ?_⟩
  rw [pairDistance, ha]
  simp only [PairHistory.meanLeft, PairHistory.meanRight, meanFlow]
  field_simp [ne_of_gt hα]
  ring

theorem zero_immigration_pair (p : PairHistory) (hm : 0 < p.rootMean) :
    p.meanLeft 0 = p.rootMean ∧ p.meanRight 0 = p.rootMean ∧
    (p.varianceLeft 0 + p.varianceRight 0 - 2 * p.covariance 0) /
      (2 * p.rootMean) = p.left + p.right := by
  refine ⟨by simp [PairHistory.meanLeft, meanFlow],
    by simp [PairHistory.meanRight, meanFlow], ?_⟩
  simp only [PairHistory.varianceLeft, PairHistory.varianceRight,
    PairHistory.covariance, varianceFlow, zero_mul, add_zero]
  field_simp [ne_of_gt hm]
  ring

theorem empty_zero_immigration (p : PairHistory) (hm : p.rootMean = 0)
    (hv : p.rootVariance = 0) :
    p.meanLeft 0 = 0 ∧ p.meanRight 0 = 0 ∧ p.varianceLeft 0 = 0 ∧
      p.varianceRight 0 = 0 ∧ p.covariance 0 = 0 := by
  simp [PairHistory.meanLeft, PairHistory.meanRight, PairHistory.varianceLeft,
    PairHistory.varianceRight, PairHistory.covariance, meanFlow, varianceFlow, hm, hv]

theorem immigration_calibration {α mi mj C : ℝ} (hα : 0 < α)
    (hmi : 0 ≤ mi) (hmj : 0 ≤ mj) (hne : mi ≠ mj) :
    calibratedImmigration mi mj (mi ^ 2 / α + mi + C) (mj ^ 2 / α + mj + C) = α := by
  have hsum : 0 < mi + mj := by
    by_contra h
    have heq : mi = mj := by linarith
    exact hne heq
  have hsq : mi ^ 2 - mj ^ 2 ≠ 0 := by
    rw [show mi ^ 2 - mj ^ 2 = (mi - mj) * (mi + mj) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (ne_of_gt hsum)
  let D := ((mi ^ 2 / α + mi + C) - (mj ^ 2 / α + mj + C)) - (mi - mj)
  have hD : α * D = mi ^ 2 - mj ^ 2 := by
    dsimp [D]
    field_simp [ne_of_gt hα]
    ring
  have hDne : D ≠ 0 := by
    intro h
    rw [h, mul_zero] at hD
    exact hsq hD.symm
  change (mi ^ 2 - mj ^ 2) / D = α
  apply (div_eq_iff hDne).mpr
  exact hD.symm

theorem ancestor_separation {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ |(a ^ 2 / α + a) - (b ^ 2 / α + b)| := by
  have hfactor : (a ^ 2 / α + a) - (b ^ 2 / α + b) =
      (a - b) * (1 + (a + b) / α) := by ring
  have hK : 1 ≤ 1 + (a + b) / α := by
    have := div_nonneg (add_nonneg ha hb) hα.le
    linarith
  rw [hfactor, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + (a + b) / α)]
  have := mul_nonneg (abs_nonneg (a - b)) (sub_nonneg.mpr hK)
  nlinarith

theorem ancestor_error_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C D : ℝ) :
    |a - b| ≤ |(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |C - D| := by
  calc
    |a - b| ≤ |(a ^ 2 / α + a) - (b ^ 2 / α + b)| := ancestor_separation hα ha hb
    _ = |((a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)) + (D - C)| := by
      congr 1
      ring
    _ ≤ |(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |D - C| := abs_add_le _ _
    _ = _ := by rw [abs_sub_comm D C]

theorem distance_error_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C D mi mj ni nj : ℝ) :
    |pairDistance α C mi mj (a ^ 2 / α + a + C) -
      pairDistance α D ni nj (b ^ 2 / α + b + D)| ≤
    (|mi - ni| + |mj - nj| +
      2 * (|(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |C - D|)) / α := by
  have hancestor := ancestor_error_bound hα ha hb C D
  have hnum : |(mi + mj - 2 * a) - (ni + nj - 2 * b)| ≤
      |mi - ni| + |mj - nj| + 2 * |a - b| := by
    calc
      _ = |((mi - ni) + (mj - nj)) + (-2) * (a - b)| := by congr 1; ring
      _ ≤ |(mi - ni) + (mj - nj)| + |(-2) * (a - b)| := abs_add_le _ _
      _ ≤ (|mi - ni| + |mj - nj|) + |(-2) * (a - b)| := by
        gcongr
        exact abs_add_le (mi - ni) (mj - nj)
      _ = _ := by rw [abs_mul]; norm_num
  simp only [pairDistance, ancestor_mean_inverse hα ha, ancestor_mean_inverse hα hb]
  rw [← sub_div, abs_div, abs_of_pos hα]
  apply (div_le_div_iff_of_pos_right hα).mpr
  linarith

/-- A strict increase in ancestor mean gives a strict increase in ancestor variance.
This is the ordering needed by reconstruction from covariance clusters. -/
theorem ancestor_order {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : ℝ) : a < b ↔ a ^ 2 / α + a + C < b ^ 2 / α + b + C := by
  have hf : (b ^ 2 / α + b + C) - (a ^ 2 / α + a + C) =
      (b - a) * (1 + (a + b) / α) := by ring
  have hK : 0 < 1 + (a + b) / α := by
    have := div_nonneg (add_nonneg ha hb) hα.le
    linarith
  constructor
  · intro hab
    have hp := mul_pos (sub_pos.mpr hab) hK
    rw [← hf] at hp
    linarith
  · intro hab
    by_contra h
    have hba : b - a ≤ 0 := by linarith
    have hp := mul_nonpos_of_nonpos_of_nonneg hba hK.le
    rw [← hf] at hp
    linarith

end CriticalTKF
