import FixedK80.Defs

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace FixedK80

lemma probability_laplace_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Integrable (fun ω => Real.exp (-a*t*M.rate ω)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact Real.continuous_exp.comp_aestronglyMeasurable
      (M.integrable.const_mul (-a*t)).aestronglyMeasurable
  · filter_upwards [M.nonneg] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have h := mul_nonneg (mul_nonneg ha ht) hω
    nlinarith

/-- Jensen's lower bound for every probability law with nonnegative rates and mean one. -/
theorem probability_laplace_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-a*t) ≤ probabilityLaplace M a t := by
  have hleft : Integrable
      (fun ω => Real.exp (-a*t)*(1+a*t) -
        (Real.exp (-a*t)*(a*t))*M.rate ω) μ :=
    (integrable_const _).sub (M.integrable.const_mul _)
  have hpoint (ω : Ω) :
      Real.exp (-a*t)*(1+a*t) - (Real.exp (-a*t)*(a*t))*M.rate ω ≤
        Real.exp (-a*t*M.rate ω) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-a*t*M.rate ω+a*t)) (le_of_lt (Real.exp_pos (-a*t)))
    have he : Real.exp (-a*t)*Real.exp (-a*t*M.rate ω+a*t) =
        Real.exp (-a*t*M.rate ω) := by rw [← Real.exp_add]; congr 1 <;> ring
    rw [he] at h
    convert h using 1 <;> ring
  have h := integral_mono_ae hleft (probability_laplace_integrable M ha ht)
    (Filter.Eventually.of_forall hpoint)
  have he : (∫ ω, Real.exp (-a*t)*(1+a*t) -
      (Real.exp (-a*t)*(a*t))*M.rate ω ∂μ) = Real.exp (-a*t) := by
    rw [integral_sub (integrable_const _) (M.integrable.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul (Real.exp (-a*t)*(a*t)) M.rate, M.mean_one]
    ring
  rw [he] at h
  exact h

end FixedK80
