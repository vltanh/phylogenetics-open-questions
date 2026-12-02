import PriorRegion.Moments

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PriorRegion

theorem normalize_homogeneous {a b c k : ℝ} (hk : k ≠ 0) :
    normalize (k * a) (k * b) (k * c) = normalize a b c := by
  ext i
  fin_cases i <;> dsimp [normalize] <;>
    rw [show k * a + k * b + k * c = k * (a + b + c) by ring, mul_div_mul_left _ _ hk]

theorem normalize_to_odds {a b c : ℝ} (hc : c ≠ 0) :
    normalize a b c = posterior (b / c) (a / c) := by
  have h := normalize_homogeneous (a := a / c) (b := b / c) (c := 1) hc
  have ha : c * (a / c) = a := by field_simp [hc]
  have hb : c * (b / c) = b := by field_simp [hc]
  rw [ha, hb, mul_one] at h
  rw [h]
  ext i
  fin_cases i <;> simp [normalize, posterior, add_comm, add_left_comm, add_assoc]

theorem posterior_odds {x y : ℝ} (hD : 1 + x + y ≠ 0) :
    posterior x y 1 / posterior x y 2 = x ∧
    posterior x y 0 / posterior x y 2 = y := by
  constructor <;> dsimp [posterior] <;> field_simp [hD]

/-- Known unequal positive topology prior weights are removed by prior-odds correction. -/
theorem corrected_topology_odds {x y τ₀ τ₁ τ₂ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    let P := normalize (τ₀ * y) (τ₁ * x) τ₂
    (P 1 * τ₂) / (P 2 * τ₁) = x ∧ (P 0 * τ₂) / (P 2 * τ₀) = y := by
  have hD : 0 < τ₀ * y + τ₁ * x + τ₂ := by positivity
  dsimp only
  constructor <;> dsimp [normalize] <;> field_simp [hD.ne', hτ₀.ne', hτ₁.ne', hτ₂.ne']
  <;> ring

theorem posterior_valid {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ i, 0 ≤ posterior x y i) ∧
    (∑ i, posterior x y i) = 1 ∧ 0 < posterior x y 2 := by
  have hD : 0 < 1 + x + y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [posterior] <;> positivity
  · simp [posterior, Fin.sum_univ_succ]
    field_simp [hD.ne']; ring
  · simpa [posterior] using one_div_pos.mpr hD

/-- The change of branch prior is genuine Bayes reweighting, not a free posterior assumption. -/
theorem integral_tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (g : Ω → ℝ) :
    (∫ ω, g ω ∂tilt π h) =
      (∫ ω, (h ω : ℝ) * g ω ∂π) / (∫ ω, (h ω : ℝ) ∂π) := by
  rw [tilt, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_withDensity_eq_integral_smul hh g]
  simp only [NNReal.smul_def, smul_eq_mul]
  ring

theorem tilt_probability {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π) :
    IsProbabilityMeasure (tilt π h) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h1 := integral_tilt π h hh hZ (fun _ => (1 : ℝ))
  simpa [hZ.ne'] using h1

theorem tilt_support {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) {p : Ω → Prop} (hp : ∀ᵐ ω ∂π, p ω) :
    ∀ᵐ ω ∂tilt π h, p ω := by
  exact (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous π _)).ae_le hp

theorem integrable_tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) {g : Ω → ℝ}
    (hg : Integrable (fun ω => (h ω : ℝ) * g ω) π) : Integrable g (tilt π h) := by
  unfold tilt
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_withDensity_iff_integrable_smul hh).2
  simpa only [NNReal.smul_def, smul_eq_mul] using hg

/-- Evidence ratios are moments under the explicitly constructed tilted probability measure. -/
theorem bayes_moments {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (z : Ω → ℝ) (φ : ℝ → ℝ) :
    normalize (∫ ω, (h ω : ℝ) * φ (z ω) ∂π)
      (∫ ω, (h ω : ℝ) * z ω ∂π) (∫ ω, (h ω : ℝ) ∂π) =
    posterior (∫ ω, z ω ∂tilt π h) (∫ ω, φ (z ω) ∂tilt π h) := by
  rw [normalize_to_odds hZ.ne', integral_tilt π h hh hZ, integral_tilt π h hh hZ]

set_option maxHeartbeats 1200000 in
/-- The exact support envelope for arbitrary continuous or discrete common priors. -/
theorem prior_region_necessity {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    (h : Ω → NNReal) (hh : Measurable h) (hZ : 0 < ∫ ω, (h ω : ℝ) ∂π)
    (z : Ω → ℝ) {α l u : ℝ} (hα : 1 ≤ α) (hl : 0 ≤ l) (hlu : l < u)
    (hz : Integrable z (tilt π h))
    (hp : Integrable (fun ω => (z ω) ^ α) (tilt π h))
    (hs : ∀ᵐ ω ∂π, z ω ∈ Icc l u) :
    TwoAtomMoments (fun t : ℝ => t ^ α) l u
      (∫ ω, z ω ∂tilt π h) (∫ ω, (z ω) ^ α ∂tilt π h) := by
  let μ := tilt π h
  letI : IsProbabilityMeasure μ := tilt_probability π h hh hZ
  let φ : ℝ → ℝ := fun t => t ^ α
  have hs' : ∀ᵐ ω ∂μ, z ω ∈ Icc l u := tilt_support π h hs
  have hc : ConvexOn ℝ (Icc l u) φ :=
    (convexOn_rpow hα).subset (fun _ hx => hl.trans hx.1) (convex_Icc _ _)
  have cont : ContinuousOn φ (Icc l u) :=
    (Real.continuous_rpow_const (zero_le_one.trans hα)).continuousOn
  have hm := integral_moment_bounds (f := z) (φ := φ) μ hlu hc cont hz hp hs'
  exact (power_moment_iff (x := ∫ ω, z ω ∂μ) (y := ∫ ω, φ (z ω) ∂μ) hα hl hlu).mpr hm

/-- Inverse Bayes: division by the positive lowest-count likelihood gives a prior witness. -/
theorem inverse_bayes_two_atoms {l t w H₀ H₁ : ℝ} (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (φ : ℝ → ℝ) :
    normalize (((1 - w) / H₀) * H₀ * φ l + (w / H₁) * H₁ * φ t)
      (((1 - w) / H₀) * H₀ * l + (w / H₁) * H₁ * t)
      (((1 - w) / H₀) * H₀ + (w / H₁) * H₁) =
    posterior (mix w l t) (mix w (φ l) (φ t)) := by
  have he₀ : ((1 - w) / H₀) * H₀ = 1 - w := div_mul_cancel₀ _ hH₀.ne'
  have he₁ : (w / H₁) * H₁ = w := div_mul_cancel₀ _ hH₁.ne'
  simp only [he₀, he₁]
  rw [show 1 - w + w = (1 : ℝ) by ring, normalize_to_odds one_ne_zero]
  simp [mix]

theorem inverse_prior_weights {w H₀ H₁ : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) :
    0 ≤ (1 - w) / H₀ ∧ 0 ≤ w / H₁ ∧ 0 < (1 - w) / H₀ + w / H₁ := by
  have h0 : 0 ≤ (1 - w) / H₀ := div_nonneg (sub_nonneg.mpr hw.2) hH₀.le
  have h1 : 0 ≤ w / H₁ := div_nonneg hw.1 hH₁.le
  refine ⟨h0, h1, ?_⟩
  by_cases hw0 : w = 0
  · simpa [hw0] using one_div_pos.mpr hH₀
  · exact add_pos_of_nonneg_of_pos h0 (div_pos (lt_of_le_of_ne hw.1 (Ne.symm hw0)) hH₁)

theorem power_change_of_coordinates {r a b : ℝ} (hr : 0 ≤ r) (hb : b ≠ 0) :
    (r ^ b) ^ (a / b) = r ^ a := by
  rw [← Real.rpow_mul hr]
  congr 1
  field_simp

theorem likelihood_factor {r a b c n : ℝ} (hr : 0 < r) (hb : b ≠ 0) :
    likelihood (c + a) n r = likelihood c n r * (r ^ b) ^ (a / b) := by
  rw [power_change_of_coordinates hr.le hb]
  dsimp [likelihood]
  rw [Real.rpow_add hr]
  ring

theorem likelihood_positive {r c n : ℝ} (hr : 0 < r) : 0 < likelihood c n r := by
  unfold likelihood
  exact div_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (by linarith) _)

theorem msc_likelihood_identity {r c n : ℝ} (hr : 0 < r) :
    (r / (r + 2)) ^ c * (1 / (r + 2)) ^ (n - c) = likelihood c n r := by
  have hd : 0 < r + 2 := by linarith
  rw [Real.div_rpow hr.le hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow,
    Real.rpow_sub hd]
  unfold likelihood
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hd c), ne_of_gt (Real.rpow_pos_of_pos hd n)]
  <;> ring

theorem likelihood_le_one {r c n : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c) (hcn : c ≤ n) :
    likelihood c n r ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < r + 2 := by linarith
  have hp0 : 0 ≤ r / (r + 2) := div_nonneg hr0.le hd.le
  have hq0 : 0 ≤ 1 / (r + 2) := by positivity
  have hp1 : r / (r + 2) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hq1 : 1 / (r + 2) ≤ 1 := (div_le_one hd).2 (by linarith)
  rw [← msc_likelihood_identity hr0]
  exact mul_le_one₀ (Real.rpow_le_one hp0 hp1 hc)
    (Real.rpow_nonneg hq0 _) (Real.rpow_le_one hq0 hq1 (sub_nonneg.mpr hcn))

theorem msc_odds_parameter {t : ℝ} :
    (3 * Real.exp t - 2) / ((3 * Real.exp t - 2) + 2) =
      1 - (2 / 3 : ℝ) * Real.exp (-t) := by
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

theorem ordered_posteriors {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    posterior x y 2 ≤ posterior x y 1 ∧ posterior x y 1 ≤ posterior x y 0 := by
  have hd : 0 ≤ 1 + x + y := by linarith
  exact ⟨div_le_div_of_nonneg_right hx hd, div_le_div_of_nonneg_right hy hd⟩

end PriorRegion
