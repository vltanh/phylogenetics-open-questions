import ReversibleTimes.Histories

noncomputable section
open Set
namespace ReversibleTimes

theorem pair_mode_pos {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    0 < pairMode λ θ t := by
  exact div_pos (Real.exp_pos _) (by dsimp; positivity)

theorem log_pair_mode {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode λ θ t) = -2 * λ * t - Real.log (1 + θ * λ) := by
  rw [pairMode, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]

theorem recover_time {λ θ : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (t : ℝ) :
    recoverTime λ θ (pairMode λ θ t) = t := by
  rw [recoverTime, log_pair_mode hλ.le hθ]
  field_simp [hλ.ne']
  ring

theorem population_bracket {λ θ t : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (ht : 0 ≤ t) :
    θ ≤ (1 / pairMode λ θ t - 1) / λ := by
  have hd : 0 < pairMode λ θ t := pair_mode_pos hλ.le hθ t
  have hden : 1 + θ * λ ≠ 0 := by positivity
  have he : pairMode λ θ t * (1 + θ * λ) ≤ 1 := by
    rw [pairMode, div_mul_cancel₀ _ hden]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  apply (le_div_iff₀ hλ).2
  apply (mul_le_mul_right hd).1
  rw [sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
  nlinarith

theorem contrast_from_modes {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode b θ t) - (b / a) * Real.log (pairMode a θ t) =
      spectralContrast a b θ := by
  rw [log_pair_mode hb.le hθ, log_pair_mode ha.le hθ]
  dsimp [spectralContrast]
  rw [mul_comm θ a, mul_comm θ b]
  field_simp [ha.ne']
  ring

theorem contrast_hasDeriv {a b θ : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) :
    HasDerivAt (spectralContrast a b)
      (b * (b - a) * θ / ((1 + a * θ) * (1 + b * θ))) θ := by
  have hb : 0 < b := ha.trans hab
  have h₁ : 1 + a * θ ≠ 0 := by positivity
  have h₂ : 1 + b * θ ≠ 0 := by positivity
  have hA := (((hasDerivAt_id θ).const_mul a).const_add 1).log h₁
  have hB := (((hasDerivAt_id θ).const_mul b).const_add 1).log h₂
  unfold spectralContrast
  convert (hA.const_mul (b / a)).sub hB using 1 <;>
    field_simp [ha.ne', h₁, h₂] <;> ring

theorem contrast_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictMonoOn (spectralContrast a b) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro θ hθ
    exact (contrast_hasDeriv ha hab hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    have ht : 0 < θ := by simpa using hθ
    rw [(contrast_hasDeriv ha hab ht).deriv]
    have hb : 0 < b := ha.trans hab
    exact div_pos (mul_pos (mul_pos hb (sub_pos.mpr hab)) ht) (by positivity)

/-- Two distinct nonzero reversible modes identify both population and time. -/
theorem two_modes_identify {a b θ η t s : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) (hη : 0 < η)
    (hA : pairMode a θ t = pairMode a η s)
    (hB : pairMode b θ t = pairMode b η s) : θ = η ∧ t = s := by
  have hb : 0 < b := ha.trans hab
  have hcontrast : spectralContrast a b θ = spectralContrast a b η := by
    rw [← contrast_from_modes ha hb hθ t, ← contrast_from_modes ha hb hη s, hA, hB]
  have he := (contrast_strictMono ha hab).injOn hθ hη hcontrast
  refine ⟨he, ?_⟩
  subst η
  have ht := congrArg (recoverTime a θ) hA
  simpa only [recover_time ha hθ] using ht

/-- The complete one-mode ambiguity is a common additive shift of all node ages. -/
theorem one_mode_fibre {λ θ η t s : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode λ θ t = pairMode λ η s ↔
      t + populationOffset λ θ = s + populationOffset λ η := by
  constructor
  · intro h
    have hh := congrArg Real.log h
    rw [log_pair_mode hλ.le hθ, log_pair_mode hλ.le hη] at hh
    dsimp [populationOffset]
    field_simp [hλ.ne']
    nlinarith
  · intro h
    apply Real.log_injOn_pos (pair_mode_pos hλ.le hθ t) (pair_mode_pos hλ.le hη s)
    rw [log_pair_mode hλ.le hθ, log_pair_mode hλ.le hη]
    dsimp [populationOffset] at h
    field_simp [hλ.ne'] at h
    nlinarith

theorem one_mode_shift {λ θ η t : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode λ η (t + populationOffset λ θ - populationOffset λ η) =
      pairMode λ θ t := by
  apply (one_mode_fibre hλ hη hθ).2
  ring

theorem one_mode_age_differences {λ θ η t₁ t₂ s₁ s₂ : ℝ}
    (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode λ θ t₁ = pairMode λ η s₁)
    (h₂ : pairMode λ θ t₂ = pairMode λ η s₂) : t₁ - t₂ = s₁ - s₂ := by
  have he₁ := (one_mode_fibre hλ hθ hη).1 h₁
  have he₂ := (one_mode_fibre hλ hθ hη).1 h₂
  linarith

theorem positive_shift_iff (λ θ η t : ℝ) :
    0 < t + populationOffset λ θ - populationOffset λ η ↔
      populationOffset λ η < t + populationOffset λ θ := by
  constructor <;> intro h <;> linarith

/-- Without a rate normalization, reciprocal time/rate scaling is invisible. -/
theorem rate_scale_invariance {λ θ t c : ℝ} (hc : c ≠ 0) :
    pairMode (c * λ) (θ / c) (t / c) = pairMode λ θ t := by
  unfold pairMode
  have h₁ : -2 * (c * λ) * (t / c) = -2 * λ * t := by field_simp [hc]; ring
  have h₂ : 1 + θ / c * (c * λ) = 1 + θ * λ := by field_simp [hc]; ring
  rw [h₁, h₂]

end ReversibleTimes
