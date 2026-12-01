module
public import YuleFit.ActualSamplingLimits
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

 def matrixFromCoordinates (x : (ℝ × ℝ) × (ℝ × ℝ)) : Mat := !![x.1.1,x.1.2;x.2.1,x.2.2]

lemma matrix_from_coordinates_continuous : Continuous matrixFromCoordinates := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · change Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1); fun_prop
  · change Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.2); fun_prop
  · change Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1); fun_prop
  · change Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.2); fun_prop

lemma pair_matrix_zero : pairMatrixMap 0=0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [pair_matrix_apply]
  simp

lemma empirical_hessian_operator_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (fun _ w => sampleHessianMap (t,ρ) w+pairMatrixMap (information t ρ)) := by
  have each (i j : Fin 2) : SampleVanishes t ρ ht hρ
      (fun _ w => emp w (fun k => rateHessian (t,ρ) k j i)+information t ρ i j) := by
    intro ε hε
    have symmetry : information t ρ j i=information t ρ i j :=
      congrArg (fun M : Mat => M i j) (information_transpose t ρ)
    simpa only [Real.norm_eq_abs,symmetry] using empirical_hessian_law_of_large_numbers t ρ ht hρ j i ε hε
  let coords : SampleFunction ((ℝ × ℝ) × (ℝ × ℝ)) := fun n w =>
    ((emp w (fun k => rateHessian (t,ρ) k 0 0)+information t ρ 0 0,
      emp w (fun k => rateHessian (t,ρ) k 1 0)+information t ρ 0 1),
     (emp w (fun k => rateHessian (t,ρ) k 0 1)+information t ρ 1 0,
      emp w (fun k => rateHessian (t,ρ) k 1 1)+information t ρ 1 1))
  have cv : SampleVanishes t ρ ht hρ (fun n w => coords n w-0) := by
    simpa only [sub_zero] using ((each 0 0).pair (each 0 1)).pair ((each 1 0).pair (each 1 1))
  let g := fun x : (ℝ × ℝ) × (ℝ × ℝ) => pairMatrixMap (matrixFromCoordinates x)
  have cg : Continuous g := pair_matrix_continuous.comp matrix_from_coordinates_continuous
  have zero : g 0=0 := by
    change pairMatrixMap (matrixFromCoordinates 0)=0
    have hm : matrixFromCoordinates 0=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hm,pair_matrix_zero]
  apply (cv.continuousAt 0 g cg.continuousAt).congr
  exact Eventually.of_forall (fun n w => by
    rw [zero,sub_zero]
    apply ContinuousLinearMap.ext
    intro v
    change pairMatrixMap (matrixFromCoordinates (coords n w)) v=
      (sampleHessianMap (t,ρ) w+pairMatrixMap (information t ρ)) v
    rw [ContinuousLinearMap.add_apply,pair_matrix_apply,sample_hessian_apply,pair_matrix_apply]
    dsimp [matrixFromCoordinates,coords]
    congr 1 <;> ring)

lemma actual_score_remainder_scaled_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (sqrtSampleScale (fun _ w => sampleScoreRemainder (t,ρ) (start w) w)) := by
  obtain ⟨B,hB,R,hR,bR⟩ := sample_score_remainder_local t ρ ht hρ
  let δ : SampleFunction (ℝ × ℝ) := fun n w => start w-(t,ρ)
  let env : SampleFunction ℝ := fun n w => emp w (fun k => (k+1:ℝ)^3)
  have dT : SampleTight t ρ ht hρ (fun n w => ‖sqrtSampleScale δ n w‖) :=
    (actual_start_scaled_tight t ρ ht hρ).norm
  have eT : SampleTight t ρ ht hρ env := empirical_polynomial_tight t ρ ht hρ 3
  have dV : SampleVanishes t ρ ht hρ (fun n w => ‖δ n w‖) := (actual_start_consistent t ρ ht hρ).norm
  have boundedProduct : SampleTight t ρ ht hρ (fun n w => B*env n w*‖sqrtSampleScale δ n w‖) :=
    ((SampleTight.const B).smul eT).smul dT
  have result : SampleVanishes t ρ ht hρ (fun n w => (B*env n w*‖sqrtSampleScale δ n w‖)*‖δ n w‖) :=
    boundedProduct.smul_vanishes dV
  let good := fun n (w : Fin n → ℕ) => ‖δ n w‖ ≤ R/2
  have bad : Tendsto (fun n => (sampleLaw t ρ ht hρ n).real {w | ¬good n w}) atTop (nhds 0) := by
    simpa only [good,not_le] using actual_start_consistent t ρ ht hρ (R/2) (half_pos hR)
  apply result.of_good_event good bad
  exact Eventually.of_forall (fun n w hw => by
    have inside : ‖start w-(t,ρ)‖ < R := (show ‖δ n w‖ ≤ R/2 from hw).trans_lt (half_lt_self hR)
    have bound := bR (start w) inside n w
    have ep : 0 ≤ env n w := emp_nonneg w _ (fun k => by positivity)
    rw [sqrtSampleScale,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (B*env n w*‖sqrtSampleScale δ n w‖)*‖δ n w‖)]
    calc
      _ ≤ Real.sqrt (n:ℝ)*(B*env n w*‖δ n w‖^2) := mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)
      _ = _ := by rw [sqrtSampleScale,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring)

end YuleFit
