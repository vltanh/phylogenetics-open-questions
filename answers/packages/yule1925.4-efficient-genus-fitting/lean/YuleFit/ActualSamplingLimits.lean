module
public import YuleFit.SampleOperations
public import YuleFit.EmpiricalAlgebra
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter MeasureTheory ProbabilityTheory

lemma empirical_centered_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (g : ℕ → ℝ) (hg : MemLp g 2 (observationLaw t ρ ht hρ)) :
    SampleVanishes t ρ ht hρ (fun _ w => emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ)) := by
  intro ε hε
  simpa only [Real.norm_eq_abs] using empirical_law_of_large_numbers t ρ ht hρ g hg ε hε

lemma empirical_mean_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (g : ℕ → ℝ) (hg : MemLp g 2 (observationLaw t ρ ht hρ)) :
    SampleTight t ρ ht hρ (fun _ w => emp w g) := by
  apply ((empirical_centered_vanishes t ρ ht hρ g hg).tight.add
    (SampleTight.const (∫ k,g k ∂observationLaw t ρ ht hρ))).congr
  exact Eventually.of_forall (fun n w => sub_add_cancel _ _)

lemma empirical_rootn_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (g : ℕ → ℝ) (hg : MemLp g 2 (observationLaw t ρ ht hρ)) :
    SampleTight t ρ ht hρ (sqrtSampleScale (fun _ w => emp w g-(∫ k,g k ∂observationLaw t ρ ht hρ))) := by
  intro η hη
  let V := variance g (observationLaw t ρ ht hρ)
  have V0 : 0 ≤ V := variance_nonneg _ _
  let K := V/η+1
  have k1 : 1 ≤ K := by dsimp [K]; linarith [div_nonneg V0 hη.le]
  have kpos : 0 < K := zero_lt_one.trans_le k1
  have product : η*K=V+η := by dsimp [K]; field_simp <;> ring
  have small : V/K^2 < η := by
    apply (div_lt_iff₀ (sq_pos_of_pos kpos)).mpr
    have inc : K ≤ K^2 := by simpa only [pow_one] using pow_le_pow_right₀ k1 (by norm_num : 1 ≤ 2)
    have multiple := mul_le_mul_of_nonneg_left inc hη.le
    rw [product] at multiple
    linarith
  refine ⟨K,kpos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have bound := empirical_scaled_chebyshev t ρ ht hρ g hg n (by omega) K kpos
  simpa only [sqrtSampleScale,smul_eq_mul,Real.norm_eq_abs] using bound.trans_lt small

lemma actual_mean_score_rootn_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleTight t ρ ht hρ (sqrtSampleScale (fun _ w => sampleMeanScore (t,ρ) w)) := by
  have each (i : Fin 2) : SampleTight t ρ ht hρ
      (sqrtSampleScale (fun _ w => emp w (fun k => rateScore t ρ k i))) := by
    have hi := empirical_rootn_tight t ρ ht hρ (fun k => rateScore t ρ k i)
      (linear_growth_memLp _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ)
        _ (rate_score_growth t ρ ht hρ i))
    simpa only [rate_score_expectation t ρ ht hρ i,sub_zero] using hi
  exact (each 0).pair (each 1)

lemma empirical_polynomial_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (r : ℕ) :
    SampleTight t ρ ht hρ (fun _ w => emp w (fun k => (k+1:ℝ)^r)) := by
  apply empirical_mean_tight
  exact polynomial_bound_memLp _ _ (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ)
    _ 1 zero_le_one r (fun k => by rw [Real.norm_of_nonneg (by positivity)]; simp only [one_mul]; exact le_rfl)

lemma inverse_information_at_start_vanishes (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleVanishes t ρ ht hρ (fun _ w =>
      pairMatrixMap (information (start w).1 (start w).2)⁻¹-pairMatrixMap (information t ρ)⁻¹) :=
  (actual_start_consistent t ρ ht hρ).continuousAt (t,ρ)
    (fun q : ℝ × ℝ => pairMatrixMap (information q.1 q.2)⁻¹)
    (inverse_information_operator_continuousAt t ρ ht hρ)

lemma inverse_information_at_start_tight (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    SampleTight t ρ ht hρ (fun _ w => pairMatrixMap (information (start w).1 (start w).2)⁻¹) := by
  apply ((inverse_information_at_start_vanishes t ρ ht hρ).tight.add
    (SampleTight.const (pairMatrixMap (information t ρ)⁻¹))).congr
  exact Eventually.of_forall (fun n w => sub_add_cancel _ _)

end YuleFit
