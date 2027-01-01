module

public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem norm_wave_sub_one (x : ℝ) :
    ‖wave x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [wave, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

theorem wave_chord (x : ℝ) (hx : x ∈ Set.Ico (-(1/2:ℝ)) (1/2)) :
    4 * |x| ≤ ‖wave x - 1‖ := by
  have h : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h' : |x| ≤ 1/2 := abs_le.mpr ⟨hx.1, hx.2.le⟩
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left h' Real.pi_pos.le
  rw [norm_wave_sub_one]
  calc
    4 * |x| = 2 * (2 / Real.pi * |Real.pi * x|) := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h) (by norm_num)

theorem wave_upper (x : ℝ) : ‖wave x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_wave_sub_one, mul_assoc]
  simpa only [abs_mul, abs_of_pos Real.pi_pos] using
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := Real.pi * x)) zero_le_two

theorem wave_variance (x : ℝ) :
    1 - (wave x).re ≤ (2 * Real.pi * x)^2 / 2 := by
  rw [wave, Complex.exp_ofReal_mul_I_re, sub_le_comm]
  exact Real.one_sub_sq_div_two_le_cos

private theorem exp_taylor_unit (z : ℂ) (hz : ‖Complex.exp z‖ = 1) :
    ‖Complex.exp z - (1 + z + z^2 / 2)‖ ≤ 4 * ‖z‖^3 := by
  rcases le_total ‖z‖ 1 with h | h
  · have hb := Complex.exp_bound h (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith only [hb, pow_nonneg (norm_nonneg z) 3]
  · calc
      _ ≤ ‖Complex.exp z‖ + (‖(1:ℂ)‖ + ‖z‖ + ‖z^2 / 2‖) := by
        grw [norm_sub_le, norm_add_le, norm_add_le]
      _ = 1 + (1 + ‖z‖ + ‖z‖^2 / 2) := by simp [hz, norm_pow]
      _ ≤ _ := by
        have h₂ := pow_le_pow_right₀ h (show 2 ≤ 3 by decide)
        have h₁ : ‖z‖ ≤ ‖z‖^3 := by simpa using pow_le_pow_right₀ h (show 1 ≤ 3 by decide)
        linarith

theorem wave_taylor (x : ℝ) :
    ‖wave x - (1 + (↑(2 * Real.pi * x) : ℂ) * Complex.I -
      (↑(2 * Real.pi * x) : ℂ)^2 / 2)‖ ≤ 4 * |2 * Real.pi * x|^3 := by
  simpa [wave, mul_pow, Complex.I_sq, norm_mul, sub_eq_add_neg, neg_div] using
    exp_taylor_unit _ (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x))

end CriticalCensus
