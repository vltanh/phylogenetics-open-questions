import YuleRecovery.Defs

noncomputable section
open MeasureTheory
namespace YuleRecovery

private theorem denom_pos {x z : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1) :
    0 < 1 + x * (1 - z) := by
  have h := mul_nonneg hx (sub_nonneg.mpr hz)
  linarith

private theorem geom_range {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ geom x z ∧ geom x z ≤ 1 := by
  have h := denom_pos hx hz1
  have h' := mul_nonneg hx (sub_nonneg.mpr hz1)
  unfold geom
  constructor
  · exact div_nonneg hz (le_of_lt h)
  · apply (div_le_iff₀ h).2
    linarith

theorem recovery_formula (F : ℝ → ℝ) (p g s t z : ℝ)
    (hS : 1 - F (1 - p) ≠ 0) :
    recover F p g s t z =
      Real.exp (-(g * t)) *
        (F (1 - p + p * kernel s t z) - F (1 - p)) / (1 - F (1 - p)) +
        cohort g s t z := by
  unfold recover raw shock affine
  rw [Real.exp_neg]
  field_simp [hS, Real.exp_ne_zero (g * t)] <;> ring

theorem cohort_one (g s t : ℝ) :
    cohort g s t 1 = 1 - Real.exp (-(g * t)) := by
  simp only [cohort, kernel, geom, sub_self, mul_zero, add_zero, div_one, mul_one]
  have hd (x : ℝ) : HasDerivAt (fun a : ℝ => -Real.exp (-(g * a)))
      (g * Real.exp (-(g * x))) x := by
    have h : HasDerivAt (fun a : ℝ => -(g * a)) (-g) x := by
      have hneg := ((hasDerivAt_id x).const_mul g).neg
      change HasDerivAt (fun a : ℝ => -(g * a)) (-(g * 1)) x at hneg
      simpa only [mul_one] using hneg
    convert h.exp.neg using 1 <;> ring
  have hc : Continuous (fun a : ℝ => g * Real.exp (-(g * a))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable (0 : ℝ) t)
  simpa [sub_eq_add_neg, add_comm] using h

theorem recover_endpoints (F : ℝ → ℝ) (p g s t : ℝ)
    (hF : F 1 = 1) (hS : 1 - F (1 - p) ≠ 0) :
    recover F p g s t 0 = 0 ∧ recover F p g s t 1 = 1 := by
  have hk0 : kernel s t 0 = 0 := by simp [kernel, geom]
  have hk1 : kernel s t 1 = 1 := by simp [kernel, geom]
  have hc0 : cohort g s t 0 = 0 := by simp [cohort, kernel, geom]
  constructor
  · rw [recovery_formula F p g s t 0 hS, hk0, hc0]
    simp
  · rw [recovery_formula F p g s t 1 hS, hk1, cohort_one]
    have harg : 1 - p + p * 1 = 1 := by ring
    rw [harg, hF, Real.exp_neg]
    field_simp [hS, Real.exp_ne_zero (g * t)] <;> ring

theorem geom_thinning (x p z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    shock p (geom x) z = (p * (1 + x) / (1 + p * x)) * geom (p * x) z := by
  have ha : 1 - p + p * z ≤ 1 := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hz1)]
  have hA : 1 + x * (1 - (1 - p + p * z)) ≠ 0 :=
    ne_of_gt (denom_pos hx ha)
  have hB : 1 + x * (1 - (1 - p)) ≠ 0 :=
    ne_of_gt (denom_pos hx (by linarith))
  have hC : 1 + p * x * (1 - z) ≠ 0 :=
    ne_of_gt (denom_pos (mul_nonneg hp hx) hz1)
  have hD : 1 + p * x ≠ 0 := by
    have h := mul_nonneg hp hx
    linarith
  unfold shock affine geom
  field_simp [hA, hB, hC, hD] <;> ring

theorem geom_growth (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (geom y z) = geom (x + y + x * y) z := by
  have h1 := denom_pos hy hz1
  have h2 := denom_pos hx (geom_range hy hz hz1).2
  have h3 := denom_pos (show 0 ≤ x + y + x * y by positivity) hz1
  change geom y z / (1 + x * (1 - geom y z)) =
    z / (1 + (x + y + x * y) * (1 - z))
  apply (div_eq_div_iff (ne_of_gt h2) (ne_of_gt h3)).2
  unfold geom
  field_simp [ne_of_gt h1] <;> ring

theorem shocks_compose (F : ℝ → ℝ) (p r z : ℝ) :
    shock r (shock p F) z = shock (p * r) F z := by
  unfold shock affine
  have h1 : 1 - p + p * (1 - r + r * z) = 1 - p * r + p * r * z := by ring
  have h2 : 1 - p + p * (1 - r) = 1 - p * r := by ring
  rw [h1, h2]
  ring

theorem mixture_bound (a u v j : ℝ) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |(a * u + j) - (a * v + j)| ≤ a := by
  rw [show (a * u + j) - (a * v + j) = a * (u - v) by ring,
    abs_mul, abs_of_nonneg ha]
  have h : |u - v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    a * |u - v| ≤ a * 1 := mul_le_mul_of_nonneg_left h ha
    _ = a := mul_one a

end YuleRecovery
