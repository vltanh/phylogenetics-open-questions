module
public import YuleRates.CriticalCompensator
public import YuleRates.CriticalLeading
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma critical_log_correction (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    ∃ C : ℝ, converges (fun t => 1/(x t)^2-t-Real.log t/4) C := by
  obtain ⟨L,hL⟩ := critical_compensator_limit x e h
  have hlog : Tendsto (fun t => Real.log (criticalR x t/t)) atTop (nhds 0) := by
    convert (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp
      (critical_r_linear x e h) using 1 <;> first | rfl | norm_num
  have hD : Tendsto (fun t => 2*criticalW x e t-Real.log (criticalR x t/t)/4)
      atTop (nhds 1) := by
    convert ((critical_w_limit x e h).const_mul 2).sub (hlog.div_const 4) using 1 <;> norm_num
  refine ⟨L-1,?_⟩
  unfold converges
  apply (hL.sub hD).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have hp := (critical_positive x e h t (by linarith)).2.2.2.1
  have ht0 : t ≠ 0 := by linarith
  rw [Real.log_div hp.ne' ht0]
  unfold criticalH criticalR
  ring

lemma critical_asymptotics (x e : ℝ → ℝ) (h : Trajectory (1/6) x e) :
    (∃ C : ℝ, converges (fun t => 1/(x t)^2-t-Real.log t/4) C) ∧
    converges (fun t => Real.sqrt t*(accuracy (x t)-1/2)) (1/2) ∧
    converges (fun t => t*(1/3-e t)) (1/2) :=
  ⟨critical_log_correction x e h,critical_accuracy_leading x e h,critical_tie_leading x e h⟩

end YuleRates
