import Mathlib

namespace WaldWhitney
open Filter Topology

/-- Positive coordinates of a moving secant can be differentiated in logarithmic scale,
including when both ends of the coordinate coincide at infinitely many indices. -/
theorem log_secant {x y δ : ℕ → ℝ} {c v : ℝ} (hc : 0<c)
    (hx : ∀ n, 0<x n) (hy : ∀ n, 0<y n)
    (xc : Tendsto x atTop (𝓝 c)) (yc : Tendsto y atTop (𝓝 c))
    (sec : Tendsto (fun n => (x n-y n)/δ n) atTop (𝓝 v)) :
    Tendsto (fun n => (Real.log (x n)-Real.log (y n))/δ n) atTop (𝓝 (v/c)) := by
  have ratio : Tendsto (fun n => x n / y n) atTop (𝓝 1) := by simpa [hc.ne'] using xc.div yc hc.ne'
  have ds : Tendsto (fun n => dslope Real.log 1 (x n/y n)) atTop (𝓝 1) := by
    have d := (continuousAt_dslope_same.mpr (Real.hasDerivAt_log one_ne_zero).differentiableAt).tendsto.comp ratio
    simpa [dslope_same,Real.deriv_log,Function.comp_def] using d
  have prod := (sec.div yc hc.ne').mul ds
  simp only [mul_one] at prod
  apply prod.congr'
  filter_upwards with n
  have id := sub_smul_dslope Real.log 1 (x n / y n)
  simp only [smul_eq_mul,Real.log_one,sub_zero,Real.log_div (hx n).ne' (hy n).ne'] at id
  rw [←id]
  field_simp [(hy n).ne']
  ring

theorem log_scale_atBot {δ : ℕ → ℝ} (nonzero : ∀ n, δ n≠0) (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (δ n)) atTop atBot :=
  Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall nonzero⟩)

theorem log_fixed {x δ : ℕ → ℝ} {c : ℝ} (hc : 0<c) (xc : Tendsto x atTop (𝓝 c))
    (neg : Tendsto (fun n => Real.log (δ n)) atTop atBot) :
    Tendsto (fun n => Real.log (x n)/Real.log (δ n)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using ((Real.continuousAt_log hc.ne').tendsto.comp xc).mul
    (tendsto_inv_atBot_zero.comp neg)

theorem log_vanishing {x δ : ℕ → ℝ} {v : ℝ} (hv : v≠0) (hx : ∀ n, 0<x n) (hd : ∀ n, δ n≠0)
    (neg : Tendsto (fun n => Real.log (δ n)) atTop atBot)
    (ratio : Tendsto (fun n => x n/δ n) atTop (𝓝 v)) :
    Tendsto (fun n => Real.log (x n)/Real.log (δ n)) atTop (𝓝 1) := by
  have zero : Tendsto (fun n => Real.log (x n/δ n)/Real.log (δ n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((Real.continuousAt_log hv).tendsto.comp ratio).mul
      (tendsto_inv_atBot_zero.comp neg)
  have sum := zero.add_const 1
  simp only [zero_add] at sum
  apply sum.congr'
  filter_upwards [(tendsto_atBot.mp neg (-1))] with n hn
  rw [Real.log_div (hx n).ne' (hd n)]
  field_simp [show Real.log (δ n) ≠ 0 by linarith]

end WaldWhitney
