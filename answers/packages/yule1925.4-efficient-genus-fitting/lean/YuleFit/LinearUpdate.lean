module
public import YuleFit.SampleHessianLimits
public import YuleFit.ExponentialUpdate
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

 def scoringCorrection {n : ℕ} (w : Fin n → ℕ) : ℝ × ℝ :=
  pairMatrixMap (information (start w).1 (start w).2)⁻¹ (sampleMeanScore (start w) w)
 def linearUpdated {n : ℕ} (w : Fin n → ℕ) := start w+scoringCorrection w

lemma linear_update_identity (A Ap M H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (δ S R : ℝ × ℝ) (inverse : Ap.comp M=ContinuousLinearMap.id ℝ (ℝ × ℝ)) :
    δ+A (S+H δ+R)-Ap S=(A-Ap) (S-M δ)+A ((H+M) δ)+A R := by
  have invert : Ap (M δ)=δ := by
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L δ) inverse
    exact h
  simp only [map_add,map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,invert]
  abel

lemma actual_linear_update_identity (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    {n : ℕ} (w : Fin n → ℕ) :
    linearUpdated w-(t,ρ)-pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w)=
      (pairMatrixMap (information (start w).1 (start w).2)⁻¹-pairMatrixMap (information t ρ)⁻¹)
        (sampleMeanScore (t,ρ) w-pairMatrixMap (information t ρ) (start w-(t,ρ)))+
      pairMatrixMap (information (start w).1 (start w).2)⁻¹
        ((sampleHessianMap (t,ρ) w+pairMatrixMap (information t ρ)) (start w-(t,ρ)))+
      pairMatrixMap (information (start w).1 (start w).2)⁻¹ (sampleScoreRemainder (t,ρ) (start w) w) := by
  have score : sampleMeanScore (start w) w=sampleMeanScore (t,ρ) w+
      sampleHessianMap (t,ρ) w (start w-(t,ρ))+sampleScoreRemainder (t,ρ) (start w) w := by
    unfold sampleScoreRemainder
    abel
  have result := linear_update_identity
    (pairMatrixMap (information (start w).1 (start w).2)⁻¹) (pairMatrixMap (information t ρ)⁻¹)
    (pairMatrixMap (information t ρ)) (sampleHessianMap (t,ρ) w) (start w-(t,ρ))
    (sampleMeanScore (t,ρ) w) (sampleScoreRemainder (t,ρ) (start w) w) (information_operator_inverse t ρ ht hρ)
  rw [← score] at result
  convert result using 1
  unfold linearUpdated scoringCorrection
  abel

/-- The linear Fisher correction cancels the actual root-n starting error. -/
lemma actual_linear_update_scaled_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (sqrtSampleScale (fun _ w =>
      linearUpdated w-(t,ρ)-pairMatrixMap (information t ρ)⁻¹ (sampleMeanScore (t,ρ) w))) := by
  have startT := actual_start_scaled_tight t ρ ht hρ
  have scoreT := actual_mean_score_rootn_tight t ρ ht hρ
  have invV := inverse_information_at_start_vanishes t ρ ht hρ
  have invT := inverse_information_at_start_tight t ρ ht hρ
  have hessV := empirical_hessian_operator_vanishes t ρ ht hρ
  have remV := actual_score_remainder_scaled_vanishes t ρ ht hρ
  have first := invV.clm_apply_tight (scoreT.sub (startT.map_clm (pairMatrixMap (information t ρ))))
  have second := invT.clm_apply_vanishes (hessV.clm_apply_tight startT)
  have third := invT.clm_apply_vanishes remV
  apply (first.add second |>.add third).congr
  exact Eventually.of_forall (fun n w => by
    simp only [sqrtSampleScale]
    rw [actual_linear_update_identity t ρ ht hρ w]
    simp only [smul_add,smul_sub,map_add,map_sub,map_smul,ContinuousLinearMap.sub_apply])

lemma actual_correction_rootn_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleTight t ρ ht hρ (sqrtSampleScale (fun _ w => scoringCorrection w)) := by
  have err := (actual_linear_update_scaled_vanishes t ρ ht hρ).tight
  have start := actual_start_scaled_tight t ρ ht hρ
  have score := (actual_mean_score_rootn_tight t ρ ht hρ).map_clm (pairMatrixMap (information t ρ)⁻¹)
  apply (err.sub start |>.add score).congr
  exact Eventually.of_forall (fun n w => by
    simp only [sqrtSampleScale,linearUpdated,smul_add,smul_sub,map_smul]
    abel)

lemma actual_correction_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (fun _ w => scoringCorrection w) :=
  sample_unscale_tight (actual_correction_rootn_tight t ρ ht hρ)

lemma estimate_as_exponential_correction {n : ℕ} (w : Fin n → ℕ) :
    estimate w=exponentialUpdate (start w) (scoringCorrection w) := by
  rw [estimate_as_exponential_update]
  congr 1

end YuleFit
