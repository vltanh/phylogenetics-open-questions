module

public import HybridConsistency.Density

@[expose] public section
namespace HybridConsistency

open MeasureTheory

lemma integral_difference_product (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ) (u v : ℝ) :
    (∫ t, (u - w t) * (v - d t) ∂μ) =
      u * v - u * (∫ t, d t ∂μ) - v * (∫ t, w t ∂μ) +
        (∫ t, w t * d t ∂μ) := by
  have heq : (fun t => (u - w t) * (v - d t)) =
      (fun t => ((u * v - u * d t) - w t * v) + w t * d t) := by
    funext t
    ring
  have hc : Integrable (fun _ : ℝ => u * v) μ := integrable_const _
  have hd' : Integrable (fun t => u * d t) μ := hd.const_mul u
  have hw' : Integrable (fun t => w t * v) μ := hw.mul_const v
  have hsub : Integrable (fun t => u * v - u * d t) μ := hc.sub hd'
  have hsub' : Integrable (fun t => u * v - u * d t - w t * v) μ := hsub.sub hw'
  rw [heq, integral_add hsub' hwd, integral_sub hsub hw', integral_sub hc hd',
    integral_const_mul u d, integral_mul_const v w]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Chebyshev's association inequality for actual probability-measure integrals.
The proof uses two successive one-variable integrals, without a Fubini hypothesis. -/
theorem associated_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (horder : ∀ s t, 0 ≤ (w s - w t) * (d s - d t)) :
    (∫ t, w t ∂μ) * (∫ t, d t ∂μ) ≤ ∫ t, w t * d t ∂μ := by
  have hinner (s : ℝ) : 0 ≤ w s * d s - w s * (∫ t, d t ∂μ) -
      d s * (∫ t, w t ∂μ) + (∫ t, w t * d t ∂μ) := by
    have h := integral_nonneg (μ := μ)
      (f := fun t => (w s - w t) * (d s - d t)) (horder s)
    rw [integral_difference_product μ w d hw hd hwd (w s) (d s)] at h
    exact h
  let W := ∫ t, w t ∂μ
  let D := ∫ t, d t ∂μ
  let Z := ∫ t, w t * d t ∂μ
  have houter := integral_nonneg (μ := μ)
    (f := fun s => w s * d s - w s * D - d s * W + Z) hinner
  have hw' : Integrable (fun s => w s * D) μ := hw.mul_const D
  have hd' : Integrable (fun s => d s * W) μ := hd.mul_const W
  have hsub : Integrable (fun s => w s * d s - w s * D) μ := hwd.sub hw'
  have hsub' : Integrable (fun s => w s * d s - w s * D - d s * W) μ := hsub.sub hd'
  have hZ : Integrable (fun _ : ℝ => Z) μ := integrable_const Z
  rw [integral_add hsub' hZ, integral_sub hsub hd', integral_sub hwd hw',
    integral_mul_const, integral_mul_const] at houter
  simp only [integral_const, probReal_univ, one_smul] at houter
  dsimp [W, D, Z] at houter
  nlinarith [houter]

theorem antitone_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (hwmono : Antitone w) (hdmono : Antitone d) :
    (∫ t, w t ∂μ) * (∫ t, d t ∂μ) ≤ ∫ t, w t * d t ∂μ := by
  apply associated_integral_bound μ w d hw hd hwd
  intro s t
  rcases le_total s t with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hwmono h)) (sub_nonneg.mpr (hdmono h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hwmono h))
      (sub_nonpos.mpr (hdmono h))

theorem antitone_margin_preservation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d : ℝ → ℝ) (hw : Integrable w μ) (hd : Integrable d μ)
    (hwd : Integrable (fun t => w t * d t) μ)
    (hwmono : Antitone w) (hdmono : Antitone d)
    (hZ : 0 < ∫ t, w t ∂μ) (hgood : 0 < ∫ t, d t ∂μ) :
    0 < ∫ t, w t * d t ∂μ := by
  exact lt_of_lt_of_le (mul_pos hZ hgood)
    (antitone_integral_bound μ w d hw hd hwd hwmono hdmono)

theorem monotone_weight_contrast (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) (hf : 0 < f) (w : ℝ → ℝ) (hw : Integrable w μ)
    (hh : Integrable (conditionalContrast f) μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hwmono : Antitone w) (hZ : 0 < ∫ t, w t ∂μ) :
    (∫ t, conditionalContrast f t ∂μ) ≤ weightedContrast μ w (conditionalContrast f) := by
  unfold weightedContrast
  apply (le_div_iff₀ hZ).mpr
  simpa only [mul_comm] using antitone_integral_bound μ w (conditionalContrast f)
    hw hh hwh hwmono (conditional_contrast_antitone f hf)

/-- No monotonicity is needed for the positive conditional-concordance floor. -/
theorem arbitrary_weight_contrast_floor (μ : Measure ℝ)
    (f : ℝ) (hf : 0 < f) (w : ℝ → ℝ) (hw : Integrable w μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hw0 : ∀ t, 0 ≤ w t) (hZ : 0 < ∫ t, w t ∂μ) :
    f / (f + 3 / 2) ≤ weightedContrast μ w (conditionalContrast f) := by
  unfold weightedContrast
  apply (le_div_iff₀ hZ).mpr
  have h := integral_mono (hw.const_mul (f / (f + 3 / 2))) hwh (fun t =>
    (mul_le_mul_of_nonneg_right (conditional_contrast_bounds f t hf).2.2 (hw0 t)).trans_eq
      (mul_comm _ _))
  simpa only [integral_const_mul] using h

theorem short_cutoff_contrast_one (μ : Measure ℝ) (f : ℝ) (hf : 0 < f)
    (w : ℝ → ℝ) (hZ : (∫ t, w t ∂μ) ≠ 0)
    (hsupport : ∀ t, w t ≠ 0 → t ≤ f) :
    weightedContrast μ w (conditionalContrast f) = 1 := by
  have heq : (fun t => w t * conditionalContrast f t) = w := by
    funext t
    by_cases hz : w t = 0
    · simp [hz]
    · rw [short_length_contrast f t hf (hsupport t hz), mul_one]
  unfold weightedContrast
  rw [heq, div_self hZ]

theorem affine_weighted_integral (μ : Measure ℝ) (w h : ℝ → ℝ)
    (hw : Integrable w μ) (hwh : Integrable (fun t => w t * h t) μ)
    (C D : ℝ) (hZ : (∫ t, w t ∂μ) ≠ 0) :
    (∫ t, w t * (C * h t + D) ∂μ) =
      (∫ t, w t ∂μ) * (C * weightedContrast μ w h + D) := by
  have heq : (fun t => w t * (C * h t + D)) =
      (fun t => C * (w t * h t) + D * w t) := by funext t; ring
  rw [heq, integral_add (hwh.const_mul C) (hw.const_mul D),
    integral_const_mul, integral_const_mul]
  unfold weightedContrast
  field_simp [hZ]
  <;> ring

/-- The mean-contrast hypothesis is the explicit interface to the MSC density law. -/
theorem monotone_length_preserves_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f a p q : ℝ) (hf : 0 < f) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (w : ℝ → ℝ)
    (hw : Integrable w μ) (hh : Integrable (conditionalContrast f) μ)
    (hwh : Integrable (fun t => w t * conditionalContrast f t) μ)
    (hwmono : Antitone w) (hZ : 0 < ∫ t, w t ∂μ)
    (hmean : (∫ t, conditionalContrast f t ∂μ) = mscContrast f)
    (hgood : 0 < channelGap a p q (mscContrast f)) :
    0 < ∫ t, w t * channelGap a p q (conditionalContrast f t) ∂μ := by
  have ht := monotone_weight_contrast μ f hf w hw hh hwh hwmono hZ
  rw [hmean] at ht
  have hg := lt_of_lt_of_le hgood (gap_mono a p q _ _ ha ha1 hp hq ht)
  unfold channelGap at hg ⊢
  rw [affine_weighted_integral μ w (conditionalContrast f) hw hwh
    (channelSlope a p q) (channelIntercept a p q) (ne_of_gt hZ)]
  exact mul_pos hZ hg

/-- A monotone noisy length observation gives a nonincreasing expected exponential
weight. Noise need not be small, unbiased, additive, or have finite variance. -/
theorem estimated_length_kernel_antitone {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (length : ℝ → Ω → ℝ)
    (hmono : ∀ z, Monotone (fun t => length t z))
    (hint : ∀ t, Integrable (fun z => Real.exp (-length t z)) ν) :
    Antitone (fun t => ∫ z, Real.exp (-length t z) ∂ν) := by
  intro s t hst
  apply integral_mono (hint t) (hint s)
  intro z
  exact Real.exp_le_exp.mpr (neg_le_neg (hmono z hst))

end HybridConsistency
