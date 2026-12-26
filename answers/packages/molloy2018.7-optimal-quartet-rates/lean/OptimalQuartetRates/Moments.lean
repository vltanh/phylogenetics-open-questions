module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section

namespace OptimalQuartetRates

theorem pattern_classes (u v w : ℝ) :
    2 * pattern u v w 1 1 (-1) (-1) = (1 + 2*u - 4*v + w) / 8 ∧
    2 * pattern u v w 1 (-1) 1 (-1) = (1 - 2*u + w) / 8 ∧
    2 * pattern u v w 1 (-1) (-1) 1 = (1 - 2*u + w) / 8 ∧
    pattern u v w (-1) 1 1 1 = (1 - w) / 16 := by
  unfold pattern
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem split_signal (r τ f : ℝ) :
    matching r τ f - rival r τ f =
      sister r τ * (1 - Real.exp (-r*f)) / 2 ∧
    fourth r τ 0 = 3 * Real.exp (-2*r*τ) / ((3+r)*(1+r)) := by
  constructor
  · unfold matching rival nonsister
    ring
  · simp only [fourth, merge, stay, mul_zero, Real.exp_zero, sub_self, zero_div,
      zero_pow (by decide : 2 ≠ 0), one_pow, zero_add, mul_one]
    ring

private lemma fourth_algebra (r τ f : ℝ) (h₁ : 1 + r ≠ 0) (h₃ : 3 + r ≠ 0) :
    fourth r τ f = (sister r τ)^2 * (1 + 2*r/(3+r) * (stay r f)^2) := by
  have eq : Real.exp (-2*r*τ) = Real.exp (-r*τ) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    ring_nf
  unfold fourth merge sister
  rw [eq]
  field_simp
  ring

theorem fourth_simple (r τ f : ℝ) (hr : 0 ≤ r) :
    fourth r τ f = (sister r τ)^2 * (1 + 2*r/(3+r) * (stay r f)^2) := by
  exact fourth_algebra r τ f (by positivity) (by positivity)

theorem swapped_affinity (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    affinity p q = 1 - p - q + 2 * Real.sqrt (p*q) := by
  unfold affinity
  rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sqrt_mul hp]
  ring

private lemma sister_derivative (τ : ℝ) :
    HasDerivAt (fun r => sister r τ) (-τ - 1) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  apply ((h.fun_neg.mul_const τ).exp.fun_div (h.const_add 1) (by norm_num)).congr_deriv
  simp

theorem fourth_slope (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    HasDerivAt (fun r => fourth r τ f) (-2*τ - 2 + 2 * Real.exp (-2*f) / 3) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have db := ((h.const_add 1).fun_neg.mul_const f).exp
  have dd := (h.const_mul 2).fun_div (h.const_add 3) (by norm_num)
  have dw := ((sister_derivative τ).fun_pow 2).fun_mul
    ((dd.fun_mul (db.fun_pow 2)).const_add 1)
  have sq : Real.exp (-2*f) = Real.exp (-f)^2 := by
    rw [pow_two, ← Real.exp_add]
    ring_nf
  apply HasDerivAt.congr_of_eventuallyEq (dw.congr_deriv ?_)
  · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (lt_min hτ hf)] with r hr
    exact fourth_algebra r τ f (by linarith [hr.1]) (by linarith [hr.1])
  · rw [sq]
    norm_num [sister]
    ring

theorem conserved_slopes (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    HasDerivAt (fun r => rival r τ f) (Real.exp (-2*f) / 12) 0 ∧
    HasDerivAt (fun r => matching r τ f) (Real.exp (-2*f) / 12 + f/2) 0 := by
  have du := sister_derivative τ
  have dw := fourth_slope τ f hτ hf
  have dq : HasDerivAt (fun r => rival r τ f) (Real.exp (-2*f) / 12) 0 := by
    apply ((((du.const_mul 2).const_sub 1).fun_add dw).div_const 8).congr_deriv
    ring
  refine ⟨dq, ?_⟩
  have gap := (du.fun_mul ((((hasDerivAt_id' (0 : ℝ)).fun_neg.mul_const f).exp).const_sub 1)).div_const 2
  apply HasDerivAt.congr_of_eventuallyEq ((dq.fun_add gap).congr_deriv ?_)
  · exact Filter.Eventually.of_forall fun r =>
      (sub_eq_iff_eq_add'.mp (split_signal r τ f).1)
  · norm_num [sister]

end OptimalQuartetRates
