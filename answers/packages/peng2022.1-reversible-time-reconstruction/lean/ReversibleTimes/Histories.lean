module

public import ReversibleTimes.Defs

@[expose] public section

noncomputable section
open Set MeasureTheory
namespace ReversibleTimes

theorem exponential_tail {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in Ioi 0, Real.exp (-r * x)) = 1 / r := by
  simpa using integral_exp_mul_Ioi (by linarith : -r < 0) 0

theorem exponential_finite {r : ℝ} (hr : 0 < r) (d : ℝ) :
    (∫ x : ℝ in 0..d, Real.exp (-r * x)) = (1 - Real.exp (-r * d)) / r := by
  have h := intervalIntegral.integral_comp_mul_right
    (a := (0 : ℝ)) (b := d) Real.exp (c := -r) (by linarith : -r ≠ 0)
  simp only [zero_mul, smul_eq_mul, integral_exp, Real.exp_zero] at h
  calc
    _ = (-r)⁻¹ * (Real.exp (d * -r) - 1) := by
      simpa only [mul_comm] using h
    _ = _ := by
      rw [show d * -r = -r * d by ring]
      field_simp [hr.ne']
      ring

theorem tail_transform {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    tailTransform c k = c / (c + k) := by
  have he : (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (-k * x)) =
      (fun x => c * Real.exp (-(c + k) * x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [tailTransform, he, integral_const_mul, exponential_tail (by linarith)]
  ring

theorem finite_transform {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (d : ℝ) :
    finiteTransform c k d = c / (c + k) * (1 - Real.exp (-(c + k) * d)) := by
  have he : (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (-k * x)) =
      (fun x => c * Real.exp (-(c + k) * x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [finiteTransform, he, intervalIntegral.integral_const_mul,
    exponential_finite (by linarith)]
  ring

theorem pair_history_exact {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairHistory decay θ t = pairMode decay θ t := by
  have hc : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  rw [pairHistory, tail_transform hc (by positivity)]
  dsimp [coalescentRate, pairMode]
  field_simp [hθ.ne', ne_of_gt (show 0 < 1 + θ * decay by positivity)]

/-- Exact cancellation of the early and all late three-lineage histories. -/
theorem triple_history_exact {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ)
    (t₁ t₂ : ℝ) : tripleHistory decay θ t₁ t₂ = tripleMode decay θ t₁ t₂ := by
  have hc : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  have he : Real.exp (-coalescentRate θ * (t₂ - t₁)) * Real.exp (-3 * decay * t₂) =
      Real.exp (-decay * (t₁ + 2 * t₂)) *
        Real.exp (-(coalescentRate θ + decay) * (t₂ - t₁)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [tripleHistory, earlyHistory, lateHistory,
    finite_transform hc hdecay, tail_transform hc (by positivity),
    tail_transform (by positivity : 0 < 3 * coalescentRate θ) (by positivity), he]
  have hratio : (3 * coalescentRate θ) / (3 * coalescentRate θ + 3 * decay) =
      coalescentRate θ / (coalescentRate θ + decay) := by
    field_simp [ne_of_gt (show 0 < coalescentRate θ + decay by linarith)]
  rw [hratio]
  have hcancel : Real.exp (-decay * (t₁ + 2 * t₂)) *
      (coalescentRate θ / (coalescentRate θ + decay) *
        (1 - Real.exp (-(coalescentRate θ + decay) * (t₂ - t₁)))) *
      (coalescentRate θ / (coalescentRate θ + 2 * decay)) +
      Real.exp (-decay * (t₁ + 2 * t₂)) *
        Real.exp (-(coalescentRate θ + decay) * (t₂ - t₁)) *
      (coalescentRate θ / (coalescentRate θ + decay)) *
      (coalescentRate θ / (coalescentRate θ + 2 * decay)) =
      Real.exp (-decay * (t₁ + 2 * t₂)) *
        (coalescentRate θ / (coalescentRate θ + decay)) *
        (coalescentRate θ / (coalescentRate θ + 2 * decay)) := by ring
  rw [hcancel]
  dsimp [coalescentRate, tripleMode]
  field_simp [hθ.ne', ne_of_gt (show 0 < 1 + θ * decay by positivity),
    ne_of_gt (show 0 < 1 + θ * decay / 2 by positivity)]

end ReversibleTimes
