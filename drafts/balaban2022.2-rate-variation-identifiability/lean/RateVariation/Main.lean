module

public import RateVariation.Algebra
public import RateVariation.Monotonicity

@[expose] public section

noncomputable section
namespace RateVariation

theorem forward_inverse_exponential {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Real.exp ((-Real.log (gammaForward α x)) * (1 / α)) = 1 + x / α := by
  have hp : 0 < 1 + x / α := by positivity
  have he : -(-α * Real.log (1 + x / α)) * (1 / α) =
      Real.log (1 + x / α) := by
    field_simp [hα.ne']
    <;> ring
  simp only [gammaForward, Real.log_exp, he, Real.exp_log hp]

/-- The explicitly stated spectral TK4 model always satisfies the fitting
constraint. Its domain is a necessary superset of physical nonnegative generators. -/
theorem spectral_fits (p : SpectralTK4) {α : ℝ} (hα : 0 < α) (hp : p.valid) :
    fitsShape p.ω
      (p.direction * (gammaForward α p.x₁ - gammaForward α p.x₂))
      (gammaForward α p.x₁ - gammaForward α p.x₂)
      (-Real.log (gammaForward α p.x₁)) (-Real.log (gammaForward α p.x₂))
      (-Real.log (gammaForward α p.x₀)) (1 / α) := by
  rcases hp with ⟨_, _, h₀, h₁, h₁₂, hz, hdir⟩
  have h₂ : 0 < p.x₂ := lt_trans h₁ h₁₂
  have hr : 0 < 1 / α := one_div_pos.mpr hα
  constructor
  · constructor
    · exact hr
    · rw [forward_inverse_exponential hα h₀.le,
        forward_inverse_exponential hα h₁.le, forward_inverse_exponential hα h₂.le]
      have hdiv := (div_le_div_iff_of_pos_right hα).2 hz
      linarith
  · rw [forward_inverse_exponential hα h₂.le,
      forward_inverse_exponential hα h₁.le, forward_inverse_exponential hα h₀.le]
    have he := congrArg
      (fun t : ℝ => t * (gammaForward α p.x₁ - gammaForward α p.x₂) / α) hdir
    nlinarith only [he]

theorem spectral_log_domain (p : SpectralTK4) {α : ℝ} (hα : 0 < α) (hp : p.valid) :
    0 < -Real.log (gammaForward α p.x₁) ∧
    -Real.log (gammaForward α p.x₁) < -Real.log (gammaForward α p.x₂) ∧
    0 < -Real.log (gammaForward α p.x₀) ∧
    0 < gammaForward α p.x₁ - gammaForward α p.x₂ := by
  rcases hp with ⟨_, _, h₀, h₁, h₁₂, _, _⟩
  have h₂ : 0 < p.x₂ := lt_trans h₁ h₁₂
  have hb₀ := gammaForward_bounds hα h₀
  have hb₁ := gammaForward_bounds hα h₁
  have hb₂ := gammaForward_bounds hα h₂
  have hgap := gammaForward_strictAnti hα h₁.le h₁₂
  have hlog := Real.log_lt_log hb₂.1 hgap
  exact ⟨by linarith [Real.log_neg hb₁.1 hb₁.2], by linarith,
    by linarith [Real.log_neg hb₀.1 hb₀.2], sub_pos.mpr hgap⟩

theorem finite_shape_unique {ω D Δ a b c α β : ℝ}
    (hω : 2 * ω - 1 ≠ 0) (hΔ : 0 < Δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hα : fitsShape ω D Δ a b c (1 / α))
    (hβ : fitsShape ω D Δ a b c (1 / β)) : α = β := by
  have h := fitsShape_unique hω hΔ ha hab hc hα hβ
  simpa only [one_div, inv_inj] using h

/-- Every unequal-composition observation from the stated positive spectral
model has exactly one finite positive fitting shape. Existence is constructive. -/
theorem spectral_shape_unique (p : SpectralTK4) {α β : ℝ}
    (hα : 0 < α) (hp : p.valid) (hω : 2 * p.ω - 1 ≠ 0)
    (hβ : fitsShape p.ω
      (p.direction * (gammaForward α p.x₁ - gammaForward α p.x₂))
      (gammaForward α p.x₁ - gammaForward α p.x₂)
      (-Real.log (gammaForward α p.x₁)) (-Real.log (gammaForward α p.x₂))
      (-Real.log (gammaForward α p.x₀)) (1 / β)) : α = β := by
  obtain ⟨ha, hab, hc, hΔ⟩ := spectral_log_domain p hα hp
  exact finite_shape_unique hω hΔ ha hab hc (spectral_fits p hα hp) hβ

theorem balanced_exact_witness :
    jcDistance 1 (1 / 4) = 9 / 4 ∧ jcDistance 2 (1 / 4) = 3 / 2 ∧
    jcDistance 1 (1 / 4) ≠ jcDistance 2 (1 / 4) ∧
    gammaForward 1 ((4 / 3 : ℝ) * jcDistance 1 (1 / 4)) = 1 / 4 ∧
    gammaForward 2 ((4 / 3 : ℝ) * jcDistance 2 (1 / 4)) = 1 / 4 ∧
    summarize (jcCounts (1 / 4)) = ⟨15 / 32, 15 / 32, 15 / 32, 15 / 32⟩ := by
  have hlog : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    calc
      Real.log (1 / 4 : ℝ) = Real.log (((2 : ℝ) ^ 2)⁻¹) := by norm_num
      _ = -(2 * Real.log 2) := by rw [Real.log_inv, Real.log_pow]; norm_num
  have hd₁ : jcDistance 1 (1 / 4) = 9 / 4 := by
    norm_num [jcDistance, gammaInverse, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
  have hd₂ : jcDistance 2 (1 / 4) = 3 / 2 := by
    have he : -Real.log (1 / 4 : ℝ) / 2 = Real.log 2 := by rw [hlog]; ring
    norm_num [jcDistance, gammaInverse, he, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hd₁, hd₂, ?_, jc_same_observation (by norm_num) (by norm_num),
    jc_same_observation (by norm_num) (by norm_num), ?_⟩
  · rw [hd₁, hd₂]
    norm_num
  · rw [jc_summary]
    norm_num

theorem boundary_same_observation {ω α λ : ℝ} (hω : ω ≠ 1)
    (hα : 0 < α) (hλ : 0 < λ) :
    (boundaryRates ω α λ).evenDecay ω = gammaInverse α λ ∧
    gammaForward α ((boundaryRates ω α λ).evenDecay ω) = λ ∧
    (boundaryRates ω α λ).meanDistance ω = boundaryDistance ω α λ := by
  have hv : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
  have he : (boundaryRates ω α λ).evenDecay ω = gammaInverse α λ := by
    simp only [boundaryRates, Rates.evenDecay, add_zero]
    field_simp [hv]
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact gammaForward_inverse hα hλ
  · unfold boundaryRates Rates.meanDistance boundaryDistance
    field_simp [hv]
    <;> ring

/-- The excluded zero odd-decay boundary has no shape information at all. -/
theorem boundary_fits_all {ω Δ c r : ℝ} (hr : 0 < r) :
    fitsShape ω ((2 * ω - 1) * Δ) Δ 0 c c r := by
  constructor
  · exact ⟨hr, by simp only [zero_mul, Real.exp_zero]; linarith⟩
  · simp only [zero_mul, Real.exp_zero]
    ring

theorem boundary_distance_witness {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    boundaryDistance ω 1 (1 / 4) = 6 * ω * (1 - ω) ∧
    boundaryDistance ω 2 (1 / 4) = 4 * ω * (1 - ω) ∧
    boundaryDistance ω 1 (1 / 4) ≠ boundaryDistance ω 2 (1 / 4) := by
  have hj := balanced_exact_witness
  have h₁ : gammaInverse 1 (1 / 4) = 3 := by
    have hd := hj.1
    unfold jcDistance at hd
    linarith
  have h₂ : gammaInverse 2 (1 / 4) = 2 := by
    have hd := hj.2.1
    unfold jcDistance at hd
    linarith
  have hd₁ : boundaryDistance ω 1 (1 / 4) = 6 * ω * (1 - ω) := by
    rw [boundaryDistance, h₁]
    ring
  have hd₂ : boundaryDistance ω 2 (1 / 4) = 4 * ω * (1 - ω) := by
    rw [boundaryDistance, h₂]
    ring
  refine ⟨hd₁, hd₂, ?_⟩
  rw [hd₁, hd₂]
  have hp : 0 < ω * (1 - ω) := mul_pos hω (sub_pos.mpr hω')
  nlinarith

end RateVariation
