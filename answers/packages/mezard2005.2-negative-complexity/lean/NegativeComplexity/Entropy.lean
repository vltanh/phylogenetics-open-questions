module

public import NegativeComplexity.Defs

@[expose] public section

namespace NegativeComplexity

open Set

private theorem entropy_continuous : Continuous entropyGap :=
  ((Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)).add
    (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1-x) by fun_prop))).div_const 2

private noncomputable def entropySlope (x : ℝ) : ℝ := (Real.log (1+x)-Real.log (1-x))/2

private theorem entropy_derivative (x : ℝ) (hx : |x| < 1) :
    HasDerivAt entropyGap (entropySlope x) x := by
  have hpos : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have hneg : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have h1 := (hasDerivAt_id x).const_add (1 : ℝ)
  have h2 := (hasDerivAt_id x).const_sub (1 : ℝ)
  have h := (((Real.hasDerivAt_mul_log hpos.ne').comp x h1).add
    ((Real.hasDerivAt_mul_log hneg.ne').comp x h2)).div_const 2
  convert h using 1
  · rfl
  · unfold entropySlope
    ring

private theorem entropy_slope_derivative (x : ℝ) (hx : |x| < 1) :
    HasDerivAt entropySlope (1/(1-x^2)) x := by
  have hpos : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have hneg : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have h1 := (hasDerivAt_id x).const_add (1 : ℝ)
  have h2 := (hasDerivAt_id x).const_sub (1 : ℝ)
  have h := (((Real.hasDerivAt_log hpos.ne').comp x h1).sub
    ((Real.hasDerivAt_log hneg.ne').comp x h2)).div_const 2
  convert h using 1
  · rfl
  · norm_num
    have hd : 1-x^2 ≠ 0 := by nlinarith [mul_pos hpos hneg]
    field_simp [hpos.ne', hneg.ne', hd]
    ring

private theorem entropy_even (x : ℝ) : entropyGap (-x) = entropyGap x := by
  simp [entropyGap, add_comm, sub_eq_add_neg]

theorem binary_entropy_contraction (m lambda : ℝ) (hm : |m| ≤ 1) (hl : |lambda| ≤ 1) :
    entropyGap (lambda * m) ≤ lambda^2 * entropyGap m := by
  let F (x : ℝ) := lambda^2*entropyGap x-entropyGap (lambda*x)
  let F' (x : ℝ) := lambda^2*entropySlope x-lambda*entropySlope (lambda*x)
  have hxl (x : ℝ) (hx : |x| < 1) : |lambda*x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) hl).trans_lt hx
  have hF (x : ℝ) (hx : |x| < 1) : HasDerivAt F (F' x) x := by
    have hout := (entropy_derivative (lambda*x) (hxl x hx)).comp x
      ((hasDerivAt_id x).const_mul lambda)
    unfold F F'
    convert ((entropy_derivative x hx).const_mul (lambda^2)).sub hout using 1
    · rfl
    · ring
  have hF' (x : ℝ) (hx : |x| < 1) :
      HasDerivAt F' (lambda^2/(1-x^2)-lambda^2/(1-(lambda*x)^2)) x := by
    have hout := (entropy_slope_derivative (lambda*x) (hxl x hx)).comp x
      ((hasDerivAt_id x).const_mul lambda)
    unfold F'
    convert ((entropy_slope_derivative x hx).const_mul (lambda^2)).sub
      (hout.const_mul lambda) using 1
    · rfl
    · ring
  have hcurv (x : ℝ) (hx : |x| < 1) :
      0 ≤ lambda^2/(1-x^2)-lambda^2/(1-(lambda*x)^2) := by
    apply sub_nonneg.mpr
    apply div_le_div_of_nonneg_left (sq_nonneg lambda)
    · nlinarith [mul_pos (sub_pos.mpr (abs_lt.mp hx).2) (by linarith [(abs_lt.mp hx).1] : 0 < 1+x)]
    · have habs : |lambda*x| ≤ |x| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg x) hl
      have hsq := sq_le_sq.mpr habs
      linarith
  have hbase0 : F 0 = 0 := by simp [F, entropyGap, weightedLog]
  have hbase1 : F' 0 = 0 := by simp [F', entropySlope]
  have hFeven (x : ℝ) : F (-x) = F x := by simp [F, entropy_even]
  have hFcont : Continuous F := (entropy_continuous.const_mul _).sub
    (entropy_continuous.comp (by fun_prop))
  have hFconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hFcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF x (by rw [abs_of_pos hx.1]; exact hx.2)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF' x (by rw [abs_of_pos hx.1]; exact hx.2)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hcurv x (by rw [abs_of_pos hx.1]; exact hx.2)
  have hpos : 0 ≤ F |m| := by
    rcases (abs_nonneg m).eq_or_lt with he | hp
    · rw [← he, hbase0]
    · have hd0 : HasDerivAt F 0 0 := (hF 0 (by norm_num)).congr_deriv hbase1
      have hs := hFconv.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
        ⟨hp.le, hm⟩ hp hd0
      rw [slope_def_field, hbase0, sub_zero, sub_zero] at hs
      simpa using (le_div_iff₀ hp).mp hs
  have hnonneg : 0 ≤ F m := by
    rcases le_or_gt 0 m with h | h
    · simpa only [abs_of_nonneg h] using hpos
    · simpa only [abs_of_neg h, hFeven] using hpos
  exact sub_nonneg.mp hnonneg

end NegativeComplexity
