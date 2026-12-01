module
public import YuleRates.Exponential
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

lemma integrable_exp_bound (f : ℝ → ℝ) (T δ M : ℝ) (hδ : 0 < δ)
    (hc : ContinuousOn f (Ioi T))
    (hb : ∀ t > T, |f t| ≤ M*Real.exp (-δ*(t-T))) : IntegrableOn f (Ioi T) := by
  apply ((integrableOn_exp_mul_Ioi (show -δ < 0 by linarith) T).const_mul
    (M*Real.exp (δ*T))).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  apply (ae_restrict_iff' measurableSet_Ioi).2
  exact ae_of_all volume fun t ht => by
    rw [Real.norm_eq_abs]
    calc
      |f t| ≤ M*Real.exp (-δ*(t-T)) := hb t ht
      _ = (M*Real.exp (δ*T))*Real.exp (-δ*t) := by
        rw [show -δ*(t-T) = δ*T+(-δ*t) by ring,Real.exp_add]
        ring

lemma integrable_square_bound (f : ℝ → ℝ) (T C : ℝ) (hT : 0 < T)
    (hc : ContinuousOn f (Ioi T)) (hb : ∀ t > T, |f t| ≤ C/t^2) :
    IntegrableOn f (Ioi T) := by
  apply ((integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hT).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  apply (ae_restrict_iff' measurableSet_Ioi).2
  exact ae_of_all volume fun t ht => by
    rw [Real.norm_eq_abs]
    simpa only [Real.rpow_neg (hT.trans ht).le,Real.rpow_two,div_eq_mul_inv] using hb t ht

lemma integrable_derivative_limit (f f' : ℝ → ℝ) (T : ℝ)
    (hf : ∀ t > T, HasDerivAt f (f' t) t) (hi : IntegrableOn f' (Ioi T)) :
    ∃ L : ℝ, Tendsto f atTop (nhds L) :=
  ⟨limUnder atTop f,MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hf hi⟩

end YuleRates
