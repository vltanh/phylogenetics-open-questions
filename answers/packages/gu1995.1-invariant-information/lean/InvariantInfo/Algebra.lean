import InvariantInfo.Defs

open scoped BigOperators

namespace InvariantInfo

variable {ι : Type*} [Fintype ι]

lemma cross_square (a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*y-b*x)^2/(a*b) = a*(y^2/b)+b*(x^2/a)-2*x*y := by
  field_simp [ha, hb]
  <;> ring

/-- Theorem 2.1: the cancellation-free determinant identity. -/
theorem wedge_identity (q d : ι → ℝ) (hq : ∀ i, q i ≠ 0) :
    wedge q d = mass q * slopeEnergy q d - (slopeSum d)^2 := by
  classical
  unfold wedge mass slopeEnergy slopeSum
  simp_rw [cross_square _ _ _ _ (hq _) (hq _)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem wedge_nonneg (q d : ι → ℝ) (hq : ∀ i, 0 < q i) : 0 ≤ wedge q d := by
  classical
  unfold wedge
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (sq_nonneg _) (mul_pos (hq i) (hq j)).le

/-- Theorem 2.1: the known-shape entry is exactly a Bernoulli information. -/
theorem fisherWW_formula (w : ℝ) (q : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWW w q = mass q / (w * (1 - w * mass q)) := by
  classical
  have hterm (i : ι) : (q i)^2/(w*q i) = q i/w := by
    field_simp [hw, hq i]
    <;> ring
  unfold fisherWW
  simp_rw [hterm]
  rw [← Finset.sum_div]
  change (mass q)^2/(1-w*mass q)+mass q/w = _
  generalize he : 1 - w * mass q = z at hz ⊢
  field_simp [hw, hz]
  rw [← he]
  ring

theorem fisherWA_formula (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWA w q d = slopeSum d / (1 - w * mass q) := by
  classical
  have hterm (i : ι) : q i*(w*d i)/(w*q i) = d i := by
    field_simp [hw, hq i]
    <;> ring
  unfold fisherWA
  simp_rw [hterm]
  change w*mass q*slopeSum d/(1-w*mass q)+slopeSum d = _
  field_simp [hz]
  <;> ring

theorem fisherAA_formula (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) :
    fisherAA w q d = w * slopeEnergy q d +
      w^2 * (slopeSum d)^2 / (1 - w * mass q) := by
  classical
  have hterm (i : ι) : (w*d i)^2/(w*q i) = w*((d i)^2/q i) := by
    field_simp [hw, hq i]
    <;> ring
  unfold fisherAA
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  unfold slopeEnergy
  ring

theorem fisherAA_wedge (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherAA w q d =
      w * (slopeEnergy q d - w * wedge q d) / (1 - w * mass q) := by
  rw [fisherAA_formula w q d hw hq, wedge_identity q d hq]
  field_simp [hz]
  <;> ring

/-- Theorem 2.1: exact Schur complement, with its nonzero denominators stated. -/
theorem efficientInfo_formula (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0)
    (hden : slopeEnergy q d - w * wedge q d ≠ 0) :
    efficientInfo w q d = closedInfo w q d := by
  classical
  unfold efficientInfo closedInfo
  rw [fisherWW_formula w q hw hq hz,
    fisherWA_formula w q d hw hq hz, fisherAA_wedge w q d hw hq hz]
  rw [wedge_identity q d hq] at hden ⊢
  generalize he : 1 - w * mass q = z at hz ⊢
  field_simp [hw, hz, hden]
  rw [← he]
  ring

/-- Theorem 2.1: the full two-parameter determinant. -/
theorem fisher_determinant (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWW w q * fisherAA w q d - (fisherWA w q d)^2 =
      wedge q d / (1 - w * mass q) := by
  rw [fisherWW_formula w q hw hq hz,
    fisherWA_formula w q d hw hq hz, fisherAA_formula w q d hw hq,
    wedge_identity q d hq]
  generalize he : 1 - w * mass q = z at hz ⊢
  field_simp [hw, hz]
  rw [← he]
  ring

theorem wedge_le_mass_energy (q d : ι → ℝ) (hq : ∀ i, q i ≠ 0) :
    wedge q d ≤ mass q * slopeEnergy q d := by
  rw [wedge_identity q d hq]
  exact sub_le_self _ (sq_nonneg _)

/-- A positive shape-information denominator is preserved by profiling. -/
theorem profiled_denominator_pos (w : ℝ) (q d : ι → ℝ)
    (hw : 0 < w) (hq : ∀ i, 0 < q i) (hz : 0 < 1-w*mass q)
    (hA : 0 < slopeEnergy q d) :
    0 < slopeEnergy q d - w * wedge q d := by
  rw [wedge_identity q d fun i => (hq i).ne']
  have h := mul_pos hz hA
  have hs := mul_nonneg hw.le (sq_nonneg (slopeSum d))
  nlinarith

theorem leading_wedge (a b : ι → ℝ) (ha : ∀ i, a i ≠ 0)
    (hK : (∑ i, a i) ≠ 0) :
    wedge a b = (∑ i, a i) * leadingConstant a b := by
  rw [wedge_identity a b ha]
  unfold mass slopeEnergy slopeSum leadingConstant
  field_simp [hK]
  <;> ring

end InvariantInfo
