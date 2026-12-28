module

public import OptimalQuartetRates.Upper

@[expose] public noncomputable section
namespace OptimalQuartetRates
open Filter Set
open scoped Topology

theorem rateInterval (τ b c : ℝ) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ a z : ℝ, 0 < a ∧ ∀ r f : ℝ, 0 < r → 0 < f → f ≤ b →
      c ≤ exponent r τ f / f^2 → r ∈ Icc a z := by
  refine ⟨min 1 (c * Real.exp (-2*b)^2 / 8), 4 / (τ*c), by positivity, ?_⟩
  intro r f hr hf fb near
  constructor
  · by_cases h : r ≤ 1
    · have low := (le_div_iff₀ (by positivity)).mp
        (near.trans (upperSlow r τ f b hr hτ hf h fb))
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  · have high := near.trans (upperFast r τ f hr hτ hf)
    have one : Real.exp (-r*τ)^2 ≤ 1/(r*τ) := by
      rw [neg_mul, Real.exp_neg, inv_pow, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [Real.add_one_le_exp (r*τ), mul_pos hr hτ]
    rw [le_div_iff₀ (by positivity)]
    have v := high.trans (mul_le_mul_of_nonneg_left one (by norm_num))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at v
    linarith

set_option maxHeartbeats 800000 in
theorem exponentContinuous (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ContinuousOn (fun r => exponent r τ f) (Ioi 0) := by
  intro r hr
  have h : 0 < r := hr
  obtain ⟨_, _, _, pos, _⟩ := rateControl r τ f h hτ hf
  apply ContinuousAt.continuousWithinAt
  have u : ContinuousAt (fun r => sister r τ) r := by unfold sister; fun_prop (disch := positivity)
  have st : ContinuousAt (fun r => stay r f) r := by unfold stay; fun_prop
  have m : ContinuousAt (fun r => merge r f) r := by unfold merge; fun_prop (disch := positivity)
  have w : ContinuousAt (fun r => fourth r τ f) r := by unfold fourth; fun_prop (disch := positivity)
  have aff : ContinuousAt (fun x => affinity (matching x τ f) (rival x τ f)) r := by
    unfold affinity matching rival nonsister
    fun_prop
  exact (aff.log pos.ne').neg

theorem finiteMaximum (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ r, Maximizes (fun s => exponent s τ f) r := by
  have pos := (rateControl 1 τ f (by norm_num) hτ hf).2.2.2.2.1
  obtain ⟨a, z, ha, inside⟩ := rateInterval τ f (exponent 1 τ f / f^2) hτ (by positivity)
  have mem := inside 1 f (by norm_num) hf le_rfl le_rfl
  have openRange : Icc a z ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  obtain ⟨r, hr, best⟩ := isCompact_Icc.exists_isMaxOn ⟨1, mem⟩
    ((exponentContinuous τ f hτ hf).mono openRange)
  refine ⟨r, openRange hr, ?_⟩
  intro s hs
  rcases le_total (exponent s τ f) (exponent 1 τ f) with low | high
  · exact low.trans (best mem)
  · exact best (inside s f hs hf le_rfl (div_le_div_of_nonneg_right high (sq_nonneg f)))

end OptimalQuartetRates
