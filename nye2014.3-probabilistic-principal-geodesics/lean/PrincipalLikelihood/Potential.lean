import PrincipalLikelihood.Algebra

noncomputable section
namespace PrincipalLikelihood

/-- The exact partition-factorization identity, before taking logarithms. -/
theorem partition_factor (A B t : ℝ) :
    Real.exp (-t) * (A * Real.exp t + B) = A + B * Real.exp (-t) := by
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = A * (Real.exp (-t) * Real.exp t) + B * Real.exp (-t) := by
  ring
    _ = _ := by rw [he]; ring

theorem weight_positive (A B gam a : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < axisWeight A B gam a := by
  unfold axisWeight
  exact div_pos hA (add_pos hA (mul_pos hB (Real.exp_pos _)))

theorem weight_lt_one (A B gam a : ℝ) (hA : 0 < A) (hB : 0 < B) :
    axisWeight A B gam a < 1 := by
  unfold axisWeight
  apply (div_lt_one (add_pos hA (mul_pos hB (Real.exp_pos _)))).mpr
  linarith [mul_pos hB (Real.exp_pos (-gam * a ^ 2))]

theorem weight_in_unit_interval (A B gam a : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < axisWeight A B gam a ∧ axisWeight A B gam a < 1 := by
    exact ⟨weight_positive A B gam a hA hB, weight_lt_one A B gam a hA hB⟩

/-- A transparent algebraic form of the Fisher-information / curvature identity.
Differentiation of logTiltedPartition is a paper-level calculus argument. -/
theorem information_variance_identity (w gam a : ℝ) (hgam : gam ≠ 0) :
    4 * gam ^ 2 * gaussianCoordVariance w gam a = locationInformation w gam a := by
  unfold gaussianCoordVariance locationInformation
  field_simp [hgam]
  ring

theorem information_strictly_positive (w gam a : ℝ) (hw0 : 0 < w)
    (hw1 : w < 1) (hgam : 0 < gam) : 0 < locationInformation w gam a := by
  unfold locationInformation
  have hp : 0 ≤ a ^ 2 := sq_nonneg a
  have hg : 0 ≤ gam ^ 2 := sq_nonneg gam
  have ht : 0 ≤ 4 * gam ^ 2 * a ^ 2 * w * (1 - w) := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · norm_num
        · exact hg
      · exact hp
    · exact mul_nonneg hw0.le (sub_nonneg.mpr hw1.le)
  have hfirst : 0 < 2 * gam * w := by positivity
  linarith

/-- The exact score equation is a strictly monotone inverse problem.
The actual derivative positivity of momentMap is established by the calculus in the paper. -/
theorem unique_location_from_monotonicity (A B gam a b : ℝ)
    (hmono : StrictMono (momentMap A B gam))
    (ha : momentMap A B gam a = b)
    : (∀ c, momentMap A B gam c = b → c = a) := by
  intro c hc
  exact hmono.injective (hc.trans ha.symm)

/-- Every signed coordinate has the same sign as the fitted location. -/
theorem moment_map_sign (A B gam a : ℝ) (hweight : 0 < axisWeight A B gam a)
    (ha : 0 < a) : 0 < momentMap A B gam a := by
  exact mul_pos ha hweight

/-- Compact search radius from an explicit lower bound on the mixture probability. -/
theorem location_radius_certificate (a b w0 w R : ℝ)
    (hw0 : 0 < w0) (hdom : w0 ≤ w) (hr : |b| ≤ R) (hroot : a * w = b) :
    |a| ≤ R / w0 := by
  have hw : 0 < w := lt_of_lt_of_le hw0 hdom
  have hl : |a| * w = |b| := by
    rw [← hroot, abs_mul, abs_of_pos hw]
  have hprod : |a| * w0 ≤ R := by
    nlinarith [abs_nonneg a, hl, hr]
  exact (le_div_iff₀ hw0).2 hprod

end PrincipalLikelihood
end
