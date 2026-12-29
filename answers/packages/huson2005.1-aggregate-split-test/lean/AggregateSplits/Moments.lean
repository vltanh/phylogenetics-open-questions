module

public import AggregateSplits.Normal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem sq_mean : ∫ x, x^2 ∂stdNormal = (1:ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [stdNormal] using h

theorem fourth_mean : ∫ x, x^4 ∂stdNormal = (3:ℝ) := by
  let f := fun x : ℝ => Real.exp (x^2 / 2)
  have d (x : ℝ) : HasDerivAt f (x * f x) x := by
    convert (((hasDerivAt_id' x).fun_pow 2).div_const 2).exp using 1
    simp [f]
    ring
  have d1 : deriv f = fun x => x * f x := funext fun x => (d x).deriv
  have d2 : deriv (fun x => x * f x) = fun x => (1+x^2)*f x := by
    ext x
    rw [((hasDerivAt_id' x).fun_mul (d x)).deriv]
    ring
  have d3 : deriv (fun x => (1+x^2)*f x) = fun x => (3*x+x^3)*f x := by
    ext x
    rw [((((hasDerivAt_id' x).fun_pow 2).const_add 1).fun_mul (d x)).deriv]
    norm_num
    ring
  have d4 : deriv (fun x => (3*x+x^3)*f x) 0 = 3 := by
    rw [((((hasDerivAt_id' (0:ℝ)).const_mul 3).fun_add
      ((hasDerivAt_id' (0:ℝ)).fun_pow 3)).fun_mul (d 0)).deriv]
    simp [f]
  have hm : mgf id stdNormal = f := by
    rw [stdNormal, mgf_id_gaussianReal]
    simp [f]
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp) 4
  change iteratedDeriv 4 (mgf id stdNormal) 0 = _ at h
  rw [hm, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    d1, d2, d3, d4] at h
  exact h.symm

theorem w_Lp : MemLp w 2 stdNormal := by
  have hm : MemLp id 4 stdNormal := memLp_id_gaussianReal' _ (by norm_num)
  have h4 : Integrable (fun x : ℝ => ‖x‖^4) stdNormal :=
    (show MemLp id (↑(4:ℕ)) stdNormal by simpa).integrable_norm_pow (by decide)
  rw [memLp_two_iff_integrable_sq w_measurable.aestronglyMeasurable]
  refine h4.mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, w, ← pow_mul]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) (le_abs_self _)) _

theorem positive_Lp : MemLp (fun x : ℝ => max 0 x) 2 stdNormal := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact w_Lp.integrable (by norm_num)

theorem reflection (f : ℝ → ℝ) (h : Measurable f) (hi : Integrable f stdNormal) :
    2 * (∫ x, f x ∂stdNormal) = ∫ x, f x + f (-x) ∂stdNormal := by
  have hp : MeasurePreserving (fun x => -x) stdNormal stdNormal :=
    ⟨by fun_prop, by simp [stdNormal, gaussianReal_map_neg]⟩
  have he := integral_map hp.measurable.aemeasurable
    (f := f) (μ := stdNormal) h.aestronglyMeasurable
  rw [hp.map_eq] at he
  rw [integral_add (g := fun x => f (-x)) hi ((hp.integrable_comp h.aestronglyMeasurable).mpr hi), ← he, two_mul]

theorem w_moments :
    (∫ x, w x ∂stdNormal) = 1/2 ∧ (∫ x, w x ^ 2 ∂stdNormal) = 3/2 := by
  have h1 := reflection w w_measurable (w_Lp.integrable (by norm_num))
  have h2 := reflection (fun x => w x ^ 2) (by fun_prop) w_Lp.integrable_sq
  have h (x : ℝ) : w x + w (-x) = x^2 ∧ w x ^2 + w (-x)^2 = x^4 := by
    rcases le_total 0 x with hp | hn
    · simp [w, max_eq_right hp, max_eq_left (neg_nonpos.mpr hp), ← pow_mul]
    · simp [w, max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), ← pow_mul]
  simp_rw [(h _).1, sq_mean] at h1
  simp_rw [(h _).2, fourth_mean] at h2
  constructor <;> linarith

theorem w_variance : Var[w; stdNormal] = 5/4 := by
  rw [variance_eq_sub w_Lp, w_moments.1]
  simp only [Pi.pow_apply, w_moments.2]
  norm_num

theorem half_first_moment :
    ∫ x in Set.Ioi (0:ℝ), x * Real.exp (-(1/2) * x^2) = 1 := by
  let F := fun x : ℝ => -Real.exp (-(1/2) * x^2)
  have d (x : ℝ) : HasDerivAt F (x * Real.exp (-(1/2) * x^2)) x := by
    convert ((((hasDerivAt_id' x).fun_pow 2).const_mul (-(1/2))).exp).neg using 1
    norm_num
    ring
  have h : Tendsto F atTop (𝓝 0) := by
    have hg := (tendsto_pow_atTop (α := ℝ) (show 2 ≠ 0 by decide)).const_mul_atTop
      (show (0:ℝ) < 1/2 by norm_num)
    simpa [F, Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (d 0).continuousAt.continuousWithinAt
    (fun x _ => d x) (integrable_mul_exp_neg_mul_sq (by norm_num)).integrableOn h]
  simp [F]

theorem positive_mean : 2 * (∫ x, max 0 x ∂stdNormal) = Real.sqrt (2 / Real.pi) := by
  rw [stdNormal, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • max 0 x) =
      (Set.Ioi (0:ℝ)).indicator
        (fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(1/2) * x^2))) := by
    ext x
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    by_cases h : 0 < x
    · rw [Set.indicator_of_mem h, max_eq_right h.le]
      ring_nf
    · rw [Set.indicator_of_notMem h, max_eq_left (not_lt.mp h), mul_zero]
  rw [he, integral_indicator measurableSet_Ioi, integral_const_mul, half_first_moment, mul_one]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem square_exponential : (∫ x, Real.exp (x^2/4) ∂stdNormal) = Real.sqrt 2 := by
  rw [stdNormal, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (x^2/4)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4)*x^2) := by
    ext x
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [he, integral_const_mul, integral_gaussian]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

end AggregateSplits
