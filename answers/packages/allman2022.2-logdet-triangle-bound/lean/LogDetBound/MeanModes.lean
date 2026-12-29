module

public import LogDetBound.Spectrum
public import LogDetBound.Mixture

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

theorem kernel_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (i j : ι)
    (x y : Ω → ℝ) (hx : Integrable x μ) (hy : Integrable y μ) :
    average μ (fun ω => (Fintype.card ι : ℝ)⁻¹ • kernel i j (x ω) (y ω)) =
      (Fintype.card ι : ℝ)⁻¹ • kernel i j (∫ ω, x ω ∂μ) (∫ ω, y ω ∂μ) := by
  ext a b
  simp only [average,Matrix.of_apply,kernel,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  have hu : Integrable (fun ω => meanProj ι a b + x ω * fastProj i j a b) μ :=
    (integrable_const _).add (hx.mul_const _)
  rw [integral_const_mul,integral_add hu
    (hy.mul_const _),integral_add (integrable_const _) (hx.mul_const _),
    integral_mul_const,integral_mul_const]
  simp

theorem decay_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht : ∀ ω, 0 ≤ t ω) (hm : AEMeasurable t μ) (r : ℝ) (hr : 0 < r) :
    Integrable (fun ω => Real.exp (-r*t ω)) μ ∧ 0 < ∫ ω, Real.exp (-r*t ω) ∂μ := by
  have hi : Integrable (fun ω => Real.exp (-r*t ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable (aemeasurable_const.mul hm)).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,Function.comp_apply,Pi.mul_apply,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hr.le (ht ω))
  exact ⟨hi,average_strict μ _ hi (fun _ => Real.exp_pos _)⟩

theorem population_ratio (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (e : ℝ) (he : 0 < e) (R : Rate ι) (hp : R.π = uniform ι)
    (hg : R.Q = (scale m e)⁻¹ • generator i j e)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht : ∀ ω, 0 ≤ t ω) (hm : AEMeasurable t μ) :
    ratio (diagonal R.π) (average μ (fun ω => pairSite R (scale m e * t ω / 2))) =
    (∫ ω, Real.exp (-(1 : ℝ)*t ω) ∂μ) * (∫ ω, Real.exp (-e*t ω) ∂μ)^m := by
  have hi := (decay_integrable μ t ht hm 1 one_pos).1
  obtain ⟨hj,hp'⟩ := decay_integrable μ t ht hm e he
  simp only [hp,pair_modes m i j h e he R hp hg]
  simp only [neg_mul,one_mul] at hi
  simp only [neg_mul,one_mul] at hj hp' ⊢
  rw [kernel_mean μ i j _ _ hi hj,ratio_modes m hk i j h _ _ hp']

end

end LogDetBound
