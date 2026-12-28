module

public import LongDeletion.Defs

public section

open scoped BigOperators
open Filter

namespace LongDeletion

/-- The positive geometric tilt controls upward drift for every weight below the initial tilt. -/
theorem geometric_drift_nonpos (rates : Rates) (y h : ℝ)
    (hy : 1 ≤ y) (hyh : y ≤ h) (hh : h < 1 / (1 - rates.stop)) :
    -((rates.birth * h / (1 - (1 - rates.stop) * h)) * (y - 1) / y) + rates.birth * (y - 1) / (1 - (1 - rates.stop) * y) ≤ 0 := by
  let u := 1 - rates.stop
  have hu : 0 < u := sub_pos.mpr rates.stop_lt_one
  have hpos : 0 < y := zero_lt_one.trans_le hy
  have hproduct : h * u < 1 := (lt_div_iff₀ hu).mp hh
  have hdenom : 0 < 1 - u * h := sub_pos.mpr (by simpa only [mul_comm] using hproduct)
  have hydenom : 0 < 1 - u * y := by
    exact hdenom.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hyh hu.le) 1)
  have hmono : y / (1 - u * y) ≤ h / (1 - u * h) := by
    apply (div_le_div_iff₀ hydenom hdenom).mpr
    calc
      y * (1 - u * h) = y - y * u * h := by ring
      _ ≤ h - y * u * h := sub_le_sub_right hyh _
      _ = h * (1 - u * y) := by ring
  have hscaled : rates.birth * (y - 1) * (y / (1 - u * y)) ≤
      rates.birth * (y - 1) * (h / (1 - u * h)) :=
    mul_le_mul_of_nonneg_left hmono (mul_nonneg rates.birth_pos.le (sub_nonneg.mpr hy))
  have hresult := (div_le_div_iff_of_pos_right hpos).mpr hscaled
  have hleft : rates.birth * (y - 1) * (y / (1 - u * y)) / y =
      rates.birth * (y - 1) / (1 - u * y) := by
    field_simp
  have hright : rates.birth * (y - 1) * (h / (1 - u * h)) / y =
      (rates.birth * h / (1 - u * h)) * (y - 1) / y := by ring
  rw [hleft, hright] at hresult
  change -(rates.birth * h / (1 - u * h) * (y - 1) / y) +
    rates.birth * (y - 1) / (1 - u * y) ≤ 0
  linarith

/-- The scalar upper certificate shrinks to zero as the length cutoff increases. -/
theorem exit_bound_tends_to_zero (rates : Rates) (n : ℕ) (t h : ℝ) (hh : 1 < h) :
    Tendsto (fun K => exitBound rates n K t h) atTop (nhds 0) := by
  let c := rates.birth * h / (1 - (1 - rates.stop) * h)
  let z := 1 + (h - 1) * Real.exp (-c * t)
  change Tendsto (fun K : ℕ => min 1 (h^(n+1) / z^(K+2))) atTop (nhds 0)
  have hz : 1 < z := by
    have hProduct := mul_pos (sub_pos.mpr hh) (Real.exp_pos (-c * t))
    exact lt_add_of_pos_right 1 hProduct
  have hz' : 0 < z := zero_lt_one.trans hz
  have hinv : z⁻¹ < 1 := (inv_lt_one₀ hz').mpr hz
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hz'.le) hinv
  have hm := hp.const_mul (h^(n+1) / z^2)
  have hf (K : ℕ) : h^(n+1) / z^(K+2) = (h^(n+1) / z^2) * (z⁻¹)^K := by
    rw [pow_add, inv_pow]
    field_simp [hz'.ne']
    rw [pow_add, mul_comm]
  have heq : (fun K : ℕ => min 1 (h^(n+1) / z^(K+2))) =
      fun K => min 1 ((h^(n+1) / z^2) * (z⁻¹)^K) :=
    funext fun K => congrArg (min 1) (hf K)
  rw [heq]
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  simpa only [mul_zero, min_eq_right zero_le_one] using hone.min hm

end LongDeletion
