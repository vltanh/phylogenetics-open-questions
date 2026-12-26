import InvariantInfo.Defs

open Filter
open scoped Topology

namespace InvariantInfo

lemma shape_pos (t : ℝ) : 0 < shape t := Real.exp_pos _

lemma shape_zero : Tendsto shape atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero

lemma shape_poly_zero (n : ℕ) :
    Tendsto (fun t : ℝ => shape t * t^n) atTop (𝓝 0) := by
  simpa [shape, mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n

lemma logScale_eq (s t : ℝ) (hs : 0 < s) :
    Real.log (1+s/shape t) = logScale s t := by
  have ha := shape_pos t
  have heq : 1+s/shape t = (s+shape t)/shape t := by field_simp [ha.ne'] <;> ring
  rw [heq, Real.log_div (add_pos hs ha).ne' ha.ne']
  simp [logScale, shape, add_comm]

lemma gammaDeficit_eq (s t : ℝ) (hs : 0 < s) :
    gammaDeficit s t = 1-Real.exp (-shape t*logScale s t) := by
  simp only [gammaDeficit, deficit, logScale_eq s t hs]

/-- Lemma 3.1(a): `slope` is the actual derivative with respect to alpha. -/
theorem deficit_hasDerivAt (s alpha : ℝ) (hs : 0 < s) (ha : 0 < alpha) :
    HasDerivAt (deficit s)
      (Real.exp (-alpha*Real.log (1+s/alpha)) *
        (Real.log (1+s/alpha)-s/(s+alpha))) alpha := by
  have harg : 1+s/alpha ≠ 0 := ne_of_gt (by positivity)
  have hd := ((hasDerivAt_const alpha (1 : ℝ)).add
    ((hasDerivAt_const alpha s).div (hasDerivAt_id alpha) ha.ne')).log harg
  have he := (((hasDerivAt_id alpha).mul hd).neg).exp
  have hf := (hasDerivAt_const alpha (1 : ℝ)).sub he
  convert hf using 1
  · funext x
    simp [deficit, neg_mul]
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.mul_apply, Pi.neg_apply, id_eq,
      neg_mul]
    field_simp [ha.ne', (add_pos hs ha).ne', harg]
    <;> ring

theorem slope_hasDerivAt (s t : ℝ) (hs : 0 < s) :
    HasDerivAt (deficit s) (slope s t) (shape t) := by
  simpa only [slope, logScale_eq s t hs] using
    deficit_hasDerivAt s (shape t) hs (shape_pos t)

lemma log_increment_bounds (s a : ℝ) (hs : 0 < s) (ha : 0 < a) :
    0 ≤ Real.log (s+a)-Real.log s ∧
      Real.log (s+a)-Real.log s ≤ a/s := by
  have heq : 1+a/s = (s+a)/s := by field_simp [hs.ne'] <;> ring
  have hlog : Real.log (s+a)-Real.log s = Real.log (1+a/s) := by
    rw [heq, Real.log_div (add_pos hs ha).ne' hs.ne']
  rw [hlog]
  constructor
  · apply Real.log_nonneg
    have := div_nonneg ha.le hs.le
    linarith
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1+a/s by positivity)
    linarith

lemma log_shift_limit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => Real.log (s+shape t)) atTop (𝓝 (Real.log s)) := by
  have h : Tendsto (fun t => s+shape t) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add shape_zero
  exact (Real.continuousAt_log hs.ne').tendsto.comp h

lemma logScale_div_limit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => logScale s t / t) atTop (𝓝 1) := by
  have h := (log_shift_limit s hs).mul tendsto_inv_atTop_zero
  have h' : Tendsto (fun t => 1+Real.log (s+shape t)*t⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold logScale
  field_simp [ht.ne']
  <;> ring

lemma shape_logScale_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => shape t*logScale s t) atTop (𝓝 0) := by
  have h := (shape_poly_zero 1).mul (logScale_div_limit s hs)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']
  <;> ring

lemma shape_logScale_square_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => shape t*t*(logScale s t)^2) atTop (𝓝 0) := by
  have h := (shape_poly_zero 3).mul ((logScale_div_limit s hs).pow 2)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']
  <;> ring

lemma scaled_log_increment_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(Real.log (s+shape t)-Real.log s)) atTop (𝓝 0) := by
  have hub : Tendsto (fun t => t*shape t/s) atTop (𝓝 0) := by
    simpa [mul_comm] using (shape_poly_zero 1).div_const s
  apply squeeze_zero' _ _ hub
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht (log_increment_bounds s (shape t) hs (shape_pos t)).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := mul_le_mul_of_nonneg_left
      (log_increment_bounds s (shape t) hs (shape_pos t)).2 ht
    simpa [mul_div_assoc] using h

lemma exp_argument_small (s : ℝ) (hs : 0 < s) :
    ∀ᶠ t : ℝ in atTop, |-shape t*logScale s t| ≤ 1 := by
  have h : Tendsto (fun t => |shape t*logScale s t|) atTop (𝓝 0) := by
    simpa using (shape_logScale_zero s hs).abs
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
  simpa only [neg_mul, abs_neg] using ht.le

lemma scaled_exp_remainder_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*((1-Real.exp (-shape t*logScale s t))/shape t-logScale s t))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (shape_logScale_square_zero s hs)
  filter_upwards [eventually_gt_atTop (0 : ℝ), exp_argument_small s hs] with t ht hu
  have ha := shape_pos t
  have he := Real.abs_exp_sub_one_sub_id_le hu
  have hid : t*((1-Real.exp (-shape t*logScale s t))/shape t-logScale s t) =
      -(t/shape t)*(Real.exp (-shape t*logScale s t)-1-(-shape t*logScale s t)) := by
    field_simp [ha.ne']
    <;> ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (div_pos ht ha).le]
  calc
    t/shape t*|Real.exp (-shape t*logScale s t)-1-(-shape t*logScale s t)|
        ≤ t/shape t*(-shape t*logScale s t)^2 :=
      mul_le_mul_of_nonneg_left he (div_pos ht ha).le
    _ = shape t*t*(logScale s t)^2 := by field_simp [ha.ne'] <;> ring

/-- Lemma 3.1(b): cancellation-safe gamma probability expansion, proved analytically. -/
theorem gamma_probability_remainder (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(gammaDeficit s t/shape t-t-Real.log s)) atTop (𝓝 0) := by
  have h := (scaled_exp_remainder_zero s hs).add (scaled_log_increment_zero s hs)
  simp only [zero_add] at h
  apply h.congr
  intro t
  rw [gammaDeficit_eq s t hs]
  unfold logScale
  ring

lemma scaled_exp_difference_zero (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t^2*(Real.exp (-shape t*logScale s t)-1)) atTop (𝓝 0) := by
  have hb : Tendsto (fun t => 2*(shape t*t^3)*|logScale s t/t|) atTop (𝓝 0) := by
    have h := ((shape_poly_zero 3).mul ((logScale_div_limit s hs).abs)).const_mul 2
    simpa [mul_assoc] using h
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ), exp_argument_small s hs] with t ht hu
  have ha := shape_pos t
  have he := Real.abs_exp_sub_one_le hu
  calc
    ‖t^2*(Real.exp (-shape t*logScale s t)-1)‖
        = t^2*|Real.exp (-shape t*logScale s t)-1| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ t^2*(2*|-shape t*logScale s t|) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 2*(shape t*t^3)*|logScale s t/t| := by
      rw [abs_mul, abs_neg, abs_of_pos ha, abs_div, abs_of_pos ht]
      field_simp [ht.ne']
      <;> ring

lemma slope_factor_div_limit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => (logScale s t-s/(s+shape t))/t) atTop (𝓝 1) := by
  have hd : Tendsto (fun t => s/(s+shape t)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := s)).div
      ((tendsto_const_nhds (x := s)).add shape_zero) (by simpa using hs.ne')
    simpa [hs.ne'] using! h
  have h := (logScale_div_limit s hs).sub (hd.mul tendsto_inv_atTop_zero)
  simpa [sub_div, div_eq_mul_inv, sub_mul] using h

/-- Lemma 3.1(c): cancellation-safe expansion of the true shape derivative. -/
theorem gamma_derivative_remainder (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(slope s t-t-Real.log s+1)) atTop (𝓝 0) := by
  have hprod := (scaled_exp_difference_zero s hs).mul (slope_factor_div_limit s hs)
  have hfrac : Tendsto (fun t => t*shape t/(s+shape t)) atTop (𝓝 0) := by
    have h := (shape_poly_zero 1).div ((tendsto_const_nhds (x := s)).add shape_zero) (by simpa using hs.ne')
    simpa [mul_comm] using! h
  have h := (hprod.add (scaled_log_increment_zero s hs)).add hfrac
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold slope logScale
  field_simp [ht.ne', (add_pos hs (shape_pos t)).ne']
  <;> ring

end InvariantInfo
