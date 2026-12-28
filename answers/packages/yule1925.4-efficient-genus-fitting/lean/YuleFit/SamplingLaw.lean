module
public import YuleFit.Moments
public import YuleFit.Envelopes
public import YuleFit.SummaryGram
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open MeasureTheory

/-- The original finite-age probabilities as a probability measure, with normalization proved. -/
def genusPMF (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) : PMF ℕ := by
  refine ⟨fun k => ENNReal.ofReal (prob a θ k),?_⟩
  have eq := ENNReal.ofReal_tsum_of_nonneg (fun k => (prob_positive_core a θ ha hb hθ k).le)
    (sum_prob a θ ha hb hθ).summable
  rw [(sum_prob a θ ha hb hθ).tsum_eq,ENNReal.ofReal_one] at eq
  exact eq ▸ CompleteLattice.summable.hasSum

lemma genus_pmf_value (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    (genusPMF a θ ha hb hθ k).toReal=prob a θ k :=
  ENNReal.toReal_ofReal (prob_positive_core a θ ha hb hθ k).le

def sampleLaw (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ : Fin n => (genusPMF (cutoff t) (1/ρ)
    (cutoff_valid t ht).1 (cutoff_valid t ht).2
    (one_div_pos.mpr hρ)).toMeasure)

instance sample_law_probability (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw t ρ ht hρ n) := by unfold sampleLaw; infer_instance

lemma sample_law_singleton (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) {n : ℕ} (w : Fin n → ℕ) :
    (sampleLaw t ρ ht hρ n).real {w}=likelihood t ρ w := by
  rw [measureReal_def,sampleLaw,Measure.pi_singleton,ENNReal.toReal_prod]
  unfold likelihood
  apply Finset.prod_congr rfl
  intro i hi
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),genus_pmf_value]

lemma sample_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) {n : ℕ} (f : (Fin n → ℕ) → E)
    (hf : Integrable f (sampleLaw t ρ ht hρ n)) :
    (∫ w,f w ∂sampleLaw t ρ ht hρ n)=∑' w,likelihood t ρ w • f w := by
  rw [integral_countable hf]
  simp_rw [sample_law_singleton]

lemma sample_char_integrable (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) {n : ℕ}
    (X : (Fin n → ℕ) → ℝ) :
    Integrable (fun w => Complex.exp (Complex.I*(X w : ℂ))) (sampleLaw t ρ ht hρ n) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  exact ae_of_all _ fun w => (Complex.norm_exp_I_mul_ofReal (X w)).le

lemma sample_characteristic_function (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) {n : ℕ}
    (X : (Fin n → ℕ) → ℝ) :
    (∫ w,Complex.exp (Complex.I*(X w : ℂ)) ∂sampleLaw t ρ ht hρ n)=
      ∑' w,(likelihood t ρ w : ℂ)*Complex.exp (Complex.I*(X w : ℂ)) := by
  simpa only [Complex.real_smul] using sample_integral t ρ ht hρ _ (sample_char_integrable t ρ ht hρ X)

lemma sample_event_probability (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) {n : ℕ}
    (event : Set (Fin n → ℕ)) :
    (sampleLaw t ρ ht hρ n).real event=∑' w,event.indicator (likelihood t ρ) w := by
  classical
  have hs := (Set.to_countable event).measurableSet
  have hi : Integrable (event.indicator (fun _ => (1:ℝ))) (sampleLaw t ρ ht hρ n) :=
    (integrable_const 1).indicator hs
  rw [← integral_indicator_one hs]
  change (∫ w,event.indicator (fun _ => (1:ℝ)) w ∂sampleLaw t ρ ht hρ n)=_
  rw [sample_integral t ρ ht hρ _ hi]
  apply tsum_congr
  intro w
  by_cases hw : w ∈ event <;> simp only [Set.indicator_apply,hw,ite_true,ite_false,smul_eq_mul,mul_one,mul_zero]

lemma genus_integrable_of_summable {E : Type*} [NormedAddCommGroup E]
    (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (f : ℕ → E)
    (hf : Summable (fun k => prob a θ k*‖f k‖)) :
    Integrable f (genusPMF a θ ha hb hθ).toMeasure := by
  rw [← Measure.sum_smul_dirac (genusPMF a θ ha hb hθ).toMeasure]
  apply integrable_sum_dirac (fun k => measure_ne_top _ _)
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),genus_pmf_value] using hf

lemma genus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (f : ℕ → E)
    (hf : Integrable f (genusPMF a θ ha hb hθ).toMeasure) :
    (∫ k,f k ∂(genusPMF a θ ha hb hθ).toMeasure)=∑' k,prob a θ k • f k := by
  rw [PMF.integral_eq_tsum _ _ hf]
  simp_rw [genus_pmf_value]

end YuleFit
