module
public import YuleFit.InfluenceMoments
public import YuleFit.SampleCharacteristic
public import Mathlib.Probability.CentralLimitTheorem
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Topology
open Matrix MeasureTheory ProbabilityTheory Filter

lemma centered_char_power_limit (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ) (V : ℝ)
    (h0 : (∫ k,X k ∂μ)=0) (h2 : (∫ k,(X k)^2 ∂μ)=V) (hV : 0<V) :
    Tendsto (fun n : ℕ => (charFun (μ.map X) (Real.sqrt n)⁻¹)^n) atTop
      (nhds (Complex.exp (-(V : ℂ)/2))) := by
  let s := Real.sqrt V
  have hs : 0<s := Real.sqrt_pos.mpr hV
  have square : s^2=V := Real.sq_sqrt hV.le
  let Z : ℕ → ℝ := fun k => X k/s
  have z0 : (∫ k,Z k ∂μ)=0 := by
    change (∫ k,X k/s ∂μ)=0
    rw [integral_div,h0,zero_div]
  have z1 : (∫ k,(Z^2) k ∂μ)=1 := by
    change (∫ k,(X k/s)^2 ∂μ)=1
    simp_rw [div_pow]
    rw [integral_div,h2,square,div_self hV.ne']
  have lim := tendsto_charFun_inv_sqrt_mul_pow (P := μ)
    (measurable_of_countable Z).aemeasurable z0 z1 s
  have characteristic (u : ℝ) : charFun (μ.map Z) (u*s)=charFun (μ.map X) u := by
    have zeq : Z=(fun k => s⁻¹*X k) := by funext k; dsimp [Z]; ring
    rw [zeq,charFun_map_mul_comp (measurable_of_countable X).aemeasurable]
    congr 1
    field_simp [hs.ne']
  simp_rw [characteristic] at lim
  have castSquare : (s : ℂ)^2=(V : ℂ) := by exact_mod_cast square
  simpa only [castSquare] using lim

lemma limit_char_as_variance (t ρ : ℝ) (v : Vec) :
    (limitChar t ρ v : ℂ)=Complex.exp (-(contrastVariance t ρ v : ℂ)/2) := by
  have q : (∑ i,∑ j,v i*((information t ρ)⁻¹ i j)*v j)=contrastVariance t ρ v := by
    simp only [contrastVariance,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [limitChar,q,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The iid score CLT for the exact ordered-sample sum appearing in the original target. -/
lemma linear_score_characteristic_limit (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) :
    Tendsto (fun n : ℕ => ∑' w : Fin n → ℕ,(likelihood t ρ w : ℂ)*
      Complex.exp (Complex.I*(linearScore t ρ v w : ℂ))) atTop (nhds (limitChar t ρ v : ℂ)) := by
  have representation (n : ℕ) : (∑' w : Fin n → ℕ,(likelihood t ρ w : ℂ)*
      Complex.exp (Complex.I*(linearScore t ρ v w : ℂ)))=
      (charFun ((observationLaw t ρ ht hρ).map (influence t ρ v)) (Real.sqrt n)⁻¹)^n := by
    rw [← sample_characteristic_function t ρ ht hρ]
    simp_rw [linear_score_influence]
    exact sample_scaled_sum_characteristic t ρ ht hρ (influence t ρ v) n
  simp_rw [representation]
  by_cases hv : v=0
  · subst v
    have zero : influence t ρ 0=0 := by
      funext k
      simp [influence,rowLinear]
    rw [zero]
    change Tendsto (fun n : ℕ => (charFun ((observationLaw t ρ ht hρ).map (fun _ : ℕ => (0:ℝ))) (Real.sqrt n)⁻¹)^n) atTop _
    simpa [limitChar] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1))
  · rw [limit_char_as_variance]
    exact centered_char_power_limit _ _ _ (influence_expectation t ρ ht hρ v)
      (influence_second_moment t ρ ht hρ v) (contrast_variance_positive t ρ ht hρ v hv)

end YuleFit
