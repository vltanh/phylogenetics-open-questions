module
public import YuleFit.SamplingLaw
public import YuleFit.ResponseJacobian
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open MeasureTheory

lemma growth_norm {g : ℕ → ℝ} (hg : LinearGrowth g) : LinearGrowth (fun k => ‖g k‖) := by
  obtain ⟨C,hC,bC⟩ := hg
  exact ⟨C,hC,fun k => by simpa only [norm_norm] using bC k⟩

lemma genus_integrable_linear (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (g : ℕ → ℝ) (hg : LinearGrowth g) :
    Integrable g (genusPMF a θ ha hb hθ).toMeasure := by
  apply genus_integrable_of_summable
  simpa only [mul_one] using model_product_summable a θ ha hb hθ (growth_norm hg) (growth_const 1)

lemma genus_integrable_product (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f g : ℕ → ℝ) (hf : LinearGrowth f) (hg : LinearGrowth g) :
    Integrable (fun k => f k*g k) (genusPMF a θ ha hb hθ).toMeasure := by
  apply genus_integrable_of_summable
  simpa only [norm_mul,mul_assoc] using model_product_summable a θ ha hb hθ (growth_norm hf) (growth_norm hg)

lemma directional_score_expectation (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) :
    (∫ k,dirScore a θ x y k ∂(genusPMF a θ ha hb hθ).toMeasure)=0 := by
  have hg := directional_score_envelope a θ x y ha hb hθ
  rw [genus_integral a θ ha hb hθ _ (genus_integrable_linear a θ ha hb hθ _ hg)]
  simp only [smul_eq_mul]
  have term (k : ℕ) : prob a θ k*dirScore a θ x y k=x*partialA a θ k+y*partialShape a θ k := by
    unfold dirScore
    exact mul_div_cancel₀ _ (prob_positive_core a θ ha hb hθ k).ne'
  simp_rw [term]
  have hs := weighted_partial_summable a θ ha hb hθ (fun _ => 1) (growth_const 1)
  simp only [one_mul] at hs
  rw [((hs.1.mul_left x).tsum_add (hs.2.mul_left y)),tsum_mul_left,tsum_mul_left,
    total_cutoff_sum a θ ha hb hθ,total_shape_sum a θ ha hb hθ,mul_zero,mul_zero,add_zero]

def observationLaw (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) : Measure ℕ :=
  (genusPMF (cutoff t) (1/ρ) (cutoff_valid t ht).1 (cutoff_valid t ht).2 (one_div_pos.mpr hρ)).toMeasure

instance observation_law_probability (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) :
    IsProbabilityMeasure (observationLaw t ρ ht hρ) := by unfold observationLaw; infer_instance

lemma sample_observation_product (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (n : ℕ) :
    sampleLaw t ρ ht hρ n=Measure.pi (fun _ : Fin n => observationLaw t ρ ht hρ) := rfl

lemma rate_score_expectation (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (i : Fin 2) :
    (∫ k,rateScore t ρ k i ∂observationLaw t ρ ht hρ)=0 := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ := one_div_pos.mpr hρ
  unfold observationLaw
  fin_cases i
  · change (∫ k,(-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k
        ∂(genusPMF (cutoff t) (1/ρ) ha hb hθ).toMeasure)=0
    simpa only [dirScore,zero_mul,add_zero] using
      directional_score_expectation (cutoff t) (1/ρ) (-Real.log 2*cutoff t) 0 ha hb hθ
  · change (∫ k,rateScore t ρ k 1 ∂(genusPMF (cutoff t) (1/ρ) ha hb hθ).toMeasure)=0
    have eq : (fun k => rateScore t ρ k 1)=dirScore (cutoff t) (1/ρ) 0 (-1/ρ^2) := by
      funext k
      change -partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k=
        (0*partialA (cutoff t) (1/ρ) k+(-1/ρ^2)*partialShape (cutoff t) (1/ρ) k)/prob (cutoff t) (1/ρ) k
      ring
    rw [eq]
    exact directional_score_expectation (cutoff t) (1/ρ) 0 (-1/ρ^2) ha hb hθ

lemma rate_score_product_integral (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (i j : Fin 2) :
    (∫ k,rateScore t ρ k i*rateScore t ρ k j ∂observationLaw t ρ ht hρ)=information t ρ i j := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hi := genus_integrable_product (cutoff t) (1/ρ) ha hb (one_div_pos.mpr hρ)
    _ _ (rate_score_growth t ρ ht hρ i) (rate_score_growth t ρ ht hρ j)
  change (∫ k,rateScore t ρ k i*rateScore t ρ k j ∂(genusPMF (cutoff t) (1/ρ) ha hb (one_div_pos.mpr hρ)).toMeasure)=
    ∑' k,prob (cutoff t) (1/ρ) k*rateScore t ρ k i*rateScore t ρ k j
  rw [genus_integral (cutoff t) (1/ρ) ha hb (one_div_pos.mpr hρ) _ hi]
  simp only [smul_eq_mul,mul_assoc,information]

end YuleFit
