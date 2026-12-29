module
public import YuleFit.RateLocalBounds
public import YuleFit.SecondProbabilitySums
public import YuleFit.SampleMoments
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology BigOperators
open Filter MeasureTheory

lemma probability_partial_sum (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (i : Fin 2) :
    (∑' k,probabilityPartial (a,θ) k i)=0 := by
  fin_cases i
  · exact total_cutoff_sum a θ ha hb hθ
  · exact total_shape_sum a θ ha hb hθ

lemma probability_second_summable (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (i j : Fin 2) :
    Summable (fun k => probabilitySecond (a,θ) k i j) := by
  obtain ⟨C,hC,bC⟩ := probability_second_uniform_envelope a θ ha hb hθ
  apply Summable.of_norm_bounded
    ((geometric_shifted_power_summable (a/2) (by linarith) (by linarith) 2).mul_left C)
  intro k
  exact bC (a,θ) ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩ k i j

lemma rate_hessian_weighted_identity (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (k : ℕ) (i j : Fin 2) :
    prob (cutoff t) (1/ρ) k*rateHessian (t,ρ) k i j=
      (coordinateScale (t,ρ) i*coordinateScale (t,ρ) j)*probabilitySecond (parameterCoordinates (t,ρ)) k i j-
        prob (cutoff t) (1/ρ) k*rateScore t ρ k i*rateScore t ρ k j+
        (indexDelta i j*coordinateScale2 (t,ρ) j)*probabilityPartial (parameterCoordinates (t,ρ)) k j := by
  rw [rate_score_as_scaled_raw t ρ k i,rate_score_as_scaled_raw t ρ k j]
  unfold rateHessian logSecond logPartial parameterCoordinates
  have hp := (prob_positive_core _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) k).ne'
  field_simp
  <;> ring

lemma rate_hessian_weighted_sum (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (i j : Fin 2) :
    (∑' k,prob (cutoff t) (1/ρ) k*rateHessian (t,ρ) k i j)= -information t ρ i j := by
  have ha := (cutoff_valid t ht).1
  have hb := (cutoff_valid t ht).2
  have hθ := one_div_pos.mpr hρ
  have sec := (probability_second_summable _ _ ha hb hθ i j).mul_left
    (coordinateScale (t,ρ) i*coordinateScale (t,ρ) j)
  have product := model_product_summable _ _ ha hb hθ
    (rate_score_growth t ρ ht hρ i) (rate_score_growth t ρ ht hρ j)
  have first := (probability_partial_summable _ _ ha hb hθ j).mul_left (indexDelta i j*coordinateScale2 (t,ρ) j)
  simp_rw [rate_hessian_weighted_identity t ρ ht hρ]
  simp only [parameterCoordinates]
  rw [(sec.sub product).tsum_add first,sec.tsum_sub product,tsum_mul_left,tsum_mul_left,
    probability_second_sum _ _ ha hb hθ i j,probability_partial_sum _ _ ha hb hθ j,mul_zero,mul_zero,zero_sub,add_zero]
  rfl

lemma rate_hessian_memLp (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (i j : Fin 2) :
    MemLp (fun k => rateHessian (t,ρ) k i j) 2 (observationLaw t ρ ht hρ) := by
  obtain ⟨B,hB,eventual⟩ := rate_tensors_locally_bounded t ρ ht hρ
  have bound := mem_of_mem_nhds eventual
  exact polynomial_bound_memLp _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ)
    _ B hB.le 2 (fun k => (bound.2.2 k).2.1 i j)

/-- Fisher's identity is derived from the actual twice-differentiated mass series. -/
lemma rate_hessian_expectation (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (i j : Fin 2) :
    (∫ k,rateHessian (t,ρ) k i j ∂observationLaw t ρ ht hρ)= -information t ρ i j := by
  have integrable := (rate_hessian_memLp t ρ ht hρ i j).integrable (by norm_num : (1:ENNReal) ≤ 2)
  rw [show observationLaw t ρ ht hρ=
    (genusPMF (cutoff t) (1/ρ) (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ)).toMeasure by rfl,
    genus_integral _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ) _ integrable]
  simpa only [smul_eq_mul] using rate_hessian_weighted_sum t ρ ht hρ i j

lemma empirical_hessian_law_of_large_numbers (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (i j : Fin 2) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (sampleLaw t ρ ht hρ n).real
      {w | c < |emp w (fun k => rateHessian (t,ρ) k i j)+information t ρ i j|}) atTop (nhds 0) := by
  simpa only [rate_hessian_expectation t ρ ht hρ i j,sub_neg_eq_add] using
    empirical_law_of_large_numbers t ρ ht hρ _ (rate_hessian_memLp t ρ ht hρ i j) c hc

end YuleFit
