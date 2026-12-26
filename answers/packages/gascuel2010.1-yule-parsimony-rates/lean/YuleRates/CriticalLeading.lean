module
public import YuleRates.CriticalODE
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma critical_sqrt_bias (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    Tendsto (fun t => Real.sqrt t*x t) atTop (nhds 1) := by
  have H : Tendsto (fun t => (criticalR x t/t)⁻¹) atTop (nhds 1) := by
    convert (critical_r_linear x e h).inv₀ (by norm_num : (1:ℝ) ≠ 0) using 1 <;> norm_num
  have Hsq : Tendsto (fun t => t*(x t)^2) atTop (nhds 1) := by
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have hn := (critical_positive x e h t (by linarith)).1.ne'
    have htn : t ≠ 0 := by linarith
    dsimp only [criticalR]
    field_simp [hn,htn] <;> ring
  have Hroot : Tendsto (fun t => Real.sqrt (t*(x t)^2)) atTop (nhds 1) := by
    convert Real.continuous_sqrt.continuousAt.tendsto.comp Hsq using 1 <;> first | rfl | norm_num
  apply Hroot.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.sqrt_mul ht,Real.sqrt_sq_eq_abs,abs_of_pos (critical_positive x e h t ht).1]

lemma critical_accuracy_leading (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    converges (fun t => Real.sqrt t*(accuracy (x t)-1/2)) (1/2) := by
  have H := (critical_sqrt_bias x e h).div_const 2
  unfold converges
  convert H using 1 <;> first | (funext t; unfold accuracy; ring) | norm_num

lemma critical_tie_leading (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    converges (fun t => t*(1/3-e t)) (1/2) := by
  have H : Tendsto (fun t => criticalW x e t/(criticalR x t/t)) atTop (nhds (1/2)) := by
    convert (critical_w_limit x e h).div (critical_r_linear x e h) (by norm_num : (1:ℝ) ≠ 0) using 1 <;> norm_num
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hp := critical_positive x e h t (by linarith)
  have hn := hp.2.2.2.1.ne'
  have htn : t ≠ 0 := by linarith
  dsimp only [criticalW,criticalV]
  field_simp [hn,htn] <;> ring

end YuleRates
