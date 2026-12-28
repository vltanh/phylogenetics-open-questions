module
public import YuleFit.ScoreModelGeometry
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open Matrix MeasureTheory

/-- The actual inverse-information score contrast in the original `linearScore`. -/
def influence (t ρ : ℝ) (v : Vec) (k : ℕ) :=
  rowLinear (rateScore t ρ) ((information t ρ)⁻¹.transpose *ᵥ v) k

def contrastVariance (t ρ : ℝ) (v : Vec) := v ⬝ᵥ ((information t ρ)⁻¹ *ᵥ v)

lemma influence_growth (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    LinearGrowth (influence t ρ v) := row_linear_growth _ (rate_score_growth t ρ ht hρ) _

lemma linear_score_influence (t ρ : ℝ) (v : Vec) {n : ℕ} (w : Fin n → ℕ) :
    linearScore t ρ v w=(∑ i,influence t ρ v (w i))/Real.sqrt n := by
  unfold linearScore
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.sum_univ_two,influence,rowLinear,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  ring

lemma influence_expectation (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    (∫ k,influence t ρ v k ∂observationLaw t ρ ht hρ)=0 := by
  have hg := rate_score_growth t ρ ht hρ
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have h0 := genus_integrable_linear _ _ ha hb (one_div_pos.mpr hρ) _ (hg 0)
  have h1 := genus_integrable_linear _ _ ha hb (one_div_pos.mpr hρ) _ (hg 1)
  change Integrable (fun k => rateScore t ρ k 0) (observationLaw t ρ ht hρ) at h0
  change Integrable (fun k => rateScore t ρ k 1) (observationLaw t ρ ht hρ) at h1
  change (∫ k,((information t ρ)⁻¹.transpose *ᵥ v) 0*rateScore t ρ k 0+
    ((information t ρ)⁻¹.transpose *ᵥ v) 1*rateScore t ρ k 1 ∂observationLaw t ρ ht hρ)=0
  rw [integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul,
    rate_score_expectation t ρ ht hρ 0,rate_score_expectation t ρ ht hρ 1]
  ring

lemma influence_second_moment (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    (∫ k,(influence t ρ v k)^2 ∂observationLaw t ρ ht hρ)=contrastVariance t ρ v := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  have hg := rate_score_growth t ρ ht hρ
  have hi := genus_integrable_product _ _ ha hb hθ _ _ (influence_growth t ρ ht hρ v)
    (influence_growth t ρ ht hρ v)
  change Integrable (fun k => influence t ρ v k*influence t ρ v k) (observationLaw t ρ ht hρ) at hi
  have int : (∫ k,(influence t ρ v k)^2 ∂observationLaw t ρ ht hρ)=
      modelInner (cutoff t) (1/ρ) (influence t ρ v) (influence t ρ v) := by
    rw [show (fun k => (influence t ρ v k)^2)=(fun k => influence t ρ v k*influence t ρ v k) by funext; ring]
    change (∫ k,influence t ρ v k*influence t ρ v k ∂(genusPMF _ _ ha hb hθ).toMeasure)=_
    rw [genus_integral _ _ ha hb hθ _ hi]
    simp only [smul_eq_mul,modelInner,mul_assoc]
  rw [int]
  unfold influence
  rw [← model_gram_quadratic _ _ ha hb hθ _ hg,← information_gram]
  simp only [star_trivial]
  let I := information t ρ
  have symm : I⁻¹.transpose=I⁻¹ := by rw [Matrix.transpose_nonsing_inv,information_transpose]
  have cancel : I⁻¹*I=1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (information_posDef_core t ρ ht hρ).isUnit)
  change (I⁻¹.transpose *ᵥ v) ⬝ᵥ (I *ᵥ (I⁻¹.transpose *ᵥ v))=v ⬝ᵥ (I⁻¹ *ᵥ v)
  rw [dotProduct_comm,Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,cancel,Matrix.one_mulVec,symm]

lemma contrast_variance_positive (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) (hv : v≠0) :
    0 < contrastVariance t ρ v := by
  simpa only [contrastVariance,star_trivial] using
    (information_posDef_core t ρ ht hρ).inv.dotProduct_mulVec_pos hv

end YuleFit
