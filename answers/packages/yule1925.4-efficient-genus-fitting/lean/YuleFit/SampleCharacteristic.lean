module
public import YuleFit.SamplingLaw
public import YuleFit.ScoreLawMoments
public import Mathlib.Probability.Independence.CharacteristicFunction
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open MeasureTheory ProbabilityTheory

lemma sample_sum_char (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (X : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    charFun ((sampleLaw t ρ ht hρ n).map (fun w => ∑ i,X (w i))) u=
      (charFun ((observationLaw t ρ ht hρ).map X) u)^n := by
  have mX : Measurable X := measurable_of_countable X
  have indep : iIndepFun (fun i : Fin n => fun w : Fin n → ℕ => X (w i))
      (sampleLaw t ρ ht hρ n) := by
    rw [sample_observation_product]
    exact iIndepFun_pi (fun _ : Fin n => mX.aemeasurable)
  have meas (i : Fin n) : AEMeasurable (fun w : Fin n → ℕ => X (w i))
      (sampleLaw t ρ ht hρ n) := (measurable_of_countable _).aemeasurable
  have factor := iIndepFun.charFun_map_fun_sum_eq_prod meas indep
  have maps (i : Fin n) : (sampleLaw t ρ ht hρ n).map (fun w => X (w i))=
      (observationLaw t ρ ht hρ).map X := by
    rw [sample_observation_product]
    calc
      _ = ((Measure.pi (fun _ : Fin n => observationLaw t ρ ht hρ)).map (Function.eval i)).map X :=
        (Measure.map_map mX (measurable_pi_apply i)).symm
      _ = _ := by rw [(measurePreserving_eval (fun _ : Fin n => observationLaw t ρ ht hρ) i).map_eq]
  rw [factor]
  simp only [Finset.prod_apply,maps,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma sample_scaled_sum_characteristic (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (X : ℕ → ℝ) (n : ℕ) :
    (∫ w,Complex.exp (Complex.I*((∑ i : Fin n,X (w i))/Real.sqrt n : ℝ))
      ∂sampleLaw t ρ ht hρ n)=
      (charFun ((observationLaw t ρ ht hρ).map X) (Real.sqrt n)⁻¹)^n := by
  rw [← sample_sum_char t ρ ht hρ X n (Real.sqrt n)⁻¹,charFun_apply_real,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    congr 1
    push_cast
    ring

end YuleFit
