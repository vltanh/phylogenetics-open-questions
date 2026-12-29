module
public import YuleRates.Linear
@[expose] public noncomputable section
namespace YuleRates
open Filter Set MeasureTheory

lemma forcing_formula (a b f : ℝ → ℝ)
    (ha : ∀ t ≥ 0, ContinuousAt a t) (hb : ∀ t ≥ 0, ContinuousAt b t)
    (hf : ∀ t ≥ 0, HasDerivAt f (a t*f t+b t) t) (u : ℝ) (hu : 0 ≤ u) :
    f u*Real.exp (-primitive a u) = f 0 + ∫ t in 0..u, b t*Real.exp (-primitive a t) := by
  let F : ℝ → ℝ := fun t => f t*Real.exp (-primitive a t)
  have hF (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F (b t*Real.exp (-primitive a t)) t := by
    convert (hf t ht).mul (((primitive_deriv a ha t ht).neg).exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hc : ContinuousOn (fun t => b t*Real.exp (-primitive a t)) (Icc 0 u) :=
    fun t ht => by
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul (hb t ht.1)
      apply Real.continuous_exp.continuousAt.comp
      exact (primitive_deriv a ha t ht.1).continuousAt.neg
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hF t (by rw [uIcc_of_le hu] at ht; exact ht.1))
    (hc.intervalIntegrable_of_Icc hu)
  have h0 : F 0 = f 0 := by simp [F,primitive]
  rw [h0] at hi
  change f u*Real.exp (-primitive a u) = _
  linarith

lemma positive_forced_solution (a b f : ℝ → ℝ)
    (ha : ∀ t ≥ 0, ContinuousAt a t) (hb : ∀ t ≥ 0, ContinuousAt b t)
    (hf : ∀ t ≥ 0, HasDerivAt f (a t*f t+b t) t)
    (h0 : 0 ≤ f 0) (hp : ∀ t ≥ 0, 0 < b t) (u : ℝ) (hu : 0 < u) : 0 < f u := by
  have hc : ContinuousOn (fun t => b t*Real.exp (-primitive a t)) (Icc 0 u) :=
    fun t ht => by
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul (hb t ht.1)
      apply Real.continuous_exp.continuousAt.comp
      exact (primitive_deriv a ha t ht.1).continuousAt.neg
  have hi : 0 < ∫ t in 0..u, b t*Real.exp (-primitive a t) :=
    intervalIntegral.integral_pos hu hc
      (fun t ht => (mul_pos (hp t ht.1.le) (Real.exp_pos _)).le)
      ⟨0,⟨le_rfl,hu.le⟩,mul_pos (hp 0 le_rfl) (Real.exp_pos _)⟩
  have he := forcing_formula a b f ha hb hf u hu.le
  have hprod : 0 < f u*Real.exp (-primitive a u) := by linarith
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hprod

end YuleRates
