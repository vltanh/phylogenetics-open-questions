module

public import ReversibleTimes.Histories

@[expose] public section

noncomputable section
open Set
namespace ReversibleTimes

theorem pair_mode_pos {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    0 < pairMode decay θ t := by
  unfold pairMode
  exact div_pos (Real.exp_pos _) (by positivity)

theorem log_pair_mode {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode decay θ t) = -2 * decay * t - Real.log (1 + θ * decay) := by
  rw [pairMode, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]

theorem recover_time {decay θ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (t : ℝ) :
    recoverTime decay θ (pairMode decay θ t) = t := by
  rw [recoverTime, log_pair_mode hdecay.le hθ]
  field_simp [hdecay.ne']
  ring

theorem population_bracket {decay θ t : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (ht : 0 ≤ t) :
    θ ≤ (1 / pairMode decay θ t - 1) / decay := by
  have hd : 0 < pairMode decay θ t := pair_mode_pos hdecay.le hθ t
  have hden : 1 + θ * decay ≠ 0 := by positivity
  have he : pairMode decay θ t * (1 + θ * decay) ≤ 1 := by
    rw [pairMode, div_mul_cancel₀ _ hden]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  apply (le_div_iff₀ hdecay).2
  apply le_of_mul_le_mul_right _ hd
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
  simp only [id_eq, mul_one] at hA hB
  unfold spectralContrast
  convert (hA.const_mul (b / a)).sub hB using 1
  · field_simp [ha.ne', h₁, h₂]
    ring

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
theorem one_mode_fibre {decay θ η t s : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode decay θ t = pairMode decay η s ↔
      t + populationOffset decay θ = s + populationOffset decay η := by
  have hden : 2*decay ≠ 0 := by positivity
  have heq (v r : ℝ) (hv : 0 < v) :
      Real.log (pairMode decay v r) = -(2*decay) * (r + populationOffset decay v) := by
    rw [log_pair_mode hdecay.le hv, populationOffset]
    field_simp [hden, hdecay.ne']
    ring
  constructor
  · intro h
    have hh := congrArg Real.log h
    rw [heq θ t hθ, heq η s hη] at hh
    exact mul_left_cancel₀ (neg_ne_zero.mpr hden) hh
  · intro h
    have hf : Real.log (pairMode decay θ t) = Real.log (pairMode decay η s) := by
      rw [heq θ t hθ, heq η s hη, h]
    exact Real.log_injOn_pos (pair_mode_pos hdecay.le hθ t) (pair_mode_pos hdecay.le hη s) hf

theorem one_mode_shift {decay θ η t : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode decay η (t + populationOffset decay θ - populationOffset decay η) =
      pairMode decay θ t := by
  apply (one_mode_fibre hdecay hη hθ).2
  ring

theorem one_mode_age_differences {decay θ η t₁ t₂ s₁ s₂ : ℝ}
    (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode decay θ t₁ = pairMode decay η s₁)
    (h₂ : pairMode decay θ t₂ = pairMode decay η s₂) : t₁ - t₂ = s₁ - s₂ := by
  have he₁ := (one_mode_fibre hdecay hθ hη).1 h₁
  have he₂ := (one_mode_fibre hdecay hθ hη).1 h₂
  linarith

theorem positive_shift_iff (decay θ η t : ℝ) :
    0 < t + populationOffset decay θ - populationOffset decay η ↔
      populationOffset decay η < t + populationOffset decay θ := by
  constructor <;> intro h <;> linarith

/-- Without a rate normalization, reciprocal time/rate scaling is invisible. -/
theorem rate_scale_invariance {decay θ t c : ℝ} (hc : c ≠ 0) :
    pairMode (c * decay) (θ / c) (t / c) = pairMode decay θ t := by
  unfold pairMode
  have h₁ : -2 * (c * decay) * (t / c) = -2 * decay * t := by field_simp [hc]
  have h₂ : 1 + θ / c * (c * decay) = 1 + θ * decay := by field_simp [hc]
  rw [h₁, h₂]

end ReversibleTimes
