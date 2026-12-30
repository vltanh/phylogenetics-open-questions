module

public import LinkedConcordance.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


lemma integrate_clock (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * nu * (d + t)) *
        (c * Real.exp (-c * t))) = clockMoment c nu d := by
  have h (t : ℝ) : Real.exp (-4 * nu * (d + t)) * (c * Real.exp (-c * t)) =
      Real.exp (-4 * nu * d) * c * Real.exp (-(c + 4 * nu) * t) := by
    rw [mul_left_comm, ← Real.exp_add, mul_comm (Real.exp (-4 * nu * d)), mul_assoc c, ← Real.exp_add]
    ring_nf
  simp only [h]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero,
    Real.exp_zero, neg_div_neg_eq, clockMoment]
  ring

/-- `prop:clock` A homogeneous ancestral clock yields a positive pair moment at most one. -/
theorem clock_law (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu) (hd : 0 ≤ d) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * nu * (d + t)) *
        (c * Real.exp (-c * t))) = clockMoment c nu d ∧
      0 < clockMoment c nu d ∧ clockMoment c nu d ≤ 1 := by
  refine ⟨integrate_clock c nu d hc hnu, ?_⟩
  unfold clockMoment
  refine ⟨by positivity, ?_⟩
  apply (div_le_one (by positivity)).mpr
  have he := Real.exp_le_one_iff.mpr (show -4 * nu * d ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hd)
  exact (mul_le_of_le_one_left hc.le he).trans (le_add_of_nonneg_right (by positivity))

/-- `prop:clock` Averaging over the ancestral wait gives the pair moment. -/
theorem clock_moment_integral (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu)
    (hd : 0 ≤ d) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * nu * (d + t)) *
        (c * Real.exp (-c * t))) = clockMoment c nu d := by
  exact (clock_law c nu d hc hnu hd).1

/-- `prop:clock` The pair moment strictly reverses the divergence order. -/
theorem clock_moment_order (c nu d₁ d₂ : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    clockMoment c nu d₁ > clockMoment c nu d₂ ↔ d₁ < d₂ := by
  unfold clockMoment
  rw [gt_iff_lt, div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_left₀ hc,
    Real.exp_lt_exp, neg_mul, neg_mul, neg_mul, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (by positivity)]

/-- `prop:clock` Calibrated moments determine split ages. -/
theorem recover_date (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    Real.log (clockMoment c nu d * (c + 4 * nu) / c) / (-4 * nu) = d := by
  rw [clockMoment, div_mul_cancel₀ _ (by positivity), mul_div_cancel_right₀ _ hc.ne',
    Real.log_exp, mul_div_cancel_left₀ _ (by linarith)]

/-- `prop:clock` Moment superlevel sets equal divergence balls. -/
theorem threshold_clade {A : Type*} (d : A → A → ℝ) (a b : A)
    (c nu : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    {i | i = a ∨ clockMoment c nu (d a b) ≤ clockMoment c nu (d a i)} =
      {i | i = a ∨ d a i ≤ d a b} := by
  ext i
  exact or_congr_right <| le_iff_le_iff_lt_iff_lt.mpr
    (clock_moment_order _ _ (d a b) (d a i) hc hnu)

/-- `thm:duration` A Laplace tilt of the age prior gives explicit count weights. -/
theorem epoch_integral (L rate r : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (hr : 0 ≤ r) (j : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), rate * Real.exp (-rate * t) *
      Real.exp (-r * t) * poissonTerm (L * t) j) =
        rate / (L + rate + r) * (L / (L + rate + r)) ^ j := by
  have split (t : ℝ) : rate * Real.exp (-rate * t) *
      Real.exp (-r * t) * poissonTerm (L * t) j =
      rate * L ^ j / j.factorial * (t ^ j * Real.exp (-((L + rate + r) * t))) := by
    have e : -((L + rate + r) * t) = -rate * t + (-r * t) + -(L * t) := by ring
    rw [e, Real.exp_add, Real.exp_add, poissonTerm, mul_pow]
    ring
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (j : ℝ) + 1) (r := L + rate + r) (by positivity) (by positivity)
  have hpow (x : ℝ) : x ^ ((j : ℝ) + 1) = x ^ (j + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  simp only [add_sub_cancel_right, Real.rpow_natCast, hpow, Real.Gamma_nat_eq_factorial] at h
  simp only [split]
  rw [integral_const_mul, h, pow_succ, div_pow, div_pow]
  field_simp
  exact one_pow _

end LinkedConcordance
