import GTRScore.Defs

noncomputable section
open scoped BigOperators

namespace GTRScore

/-- The elementary exponential inequality used in the uniform score bound. -/
theorem damped_linear (x : ℝ) :
    x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
    (Real.exp_pos (-x)).le
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [he] at h
  nlinarith

/-- A row of a Markov generator acts on a [0,1]-valued vector with
absolute value at most its exit rate. The diagonal has already been
absorbed into the differences. -/
theorem generator_row_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (u0 kappa : ℝ)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |∑ k ∈ s, q k * (u k - u0)| ≤ kappa := by
  calc
    |∑ k ∈ s, q k * (u k - u0)|
        ≤ ∑ k ∈ s, |q k * (u k - u0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, q k := by
      apply Finset.sum_le_sum
      intro k hk
      have hd : |u k - u0| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hu k hk).1, (hu k hk).2, hu0.1, hu0.2]
      rw [abs_mul, abs_of_nonneg (hq k hk)]
      simpa using mul_le_mul_of_nonneg_left hd (hq k hk)
    _ ≤ kappa := hkappa

/-- First half of Lemma 1: the reset representation has a uniform lower bound. -/
theorem reset_mass_lower (lambda pi t u0 : ℝ) (hu0 : 0 ≤ u0) :
    pi * (1 - Real.exp (-lambda * t)) ≤ resetMass lambda pi t u0 := by
  unfold resetMass
  have h := mul_nonneg (Real.exp_pos (-lambda * t)).le hu0
  linarith

/-- Second half of Lemma 1, with the generator diagonal represented by
differences as in Q exp(tR). No derivative term has been discarded. -/
theorem reset_slope_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (lambda t u0 kappa : ℝ)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |resetSlope s lambda t u0 q u| ≤ kappa * Real.exp (-lambda * t) := by
  unfold resetSlope
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-lambda * t) * |∑ k ∈ s, q k * (u k - u0)|
        ≤ Real.exp (-lambda * t) * kappa :=
      mul_le_mul_of_nonneg_left
        (generator_row_bound s q u u0 kappa hq hu hu0 hkappa)
        (Real.exp_pos _).le
    _ = kappa * Real.exp (-lambda * t) := by ring

/-- The full quantitative certificate of Lemma 1. The statement remains
valid at t=0, so zero-rate mixture components need no division by zero. -/
theorem reset_log_time_bound {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (lambda pi t u0 kappa : ℝ)
    (hlambda : 0 < lambda) (hpi : 0 < pi) (ht : 0 ≤ t)
    (hk0 : 0 ≤ kappa)
    (hq : ∀ k ∈ s, 0 ≤ q k)
    (hu : ∀ k ∈ s, 0 ≤ u k ∧ u k ≤ 1)
    (hu0 : 0 ≤ u0 ∧ u0 ≤ 1)
    (hkappa : (∑ k ∈ s, q k) ≤ kappa) :
    |t * resetSlope s lambda t u0 q u| ≤
      (kappa / (lambda * pi)) * resetMass lambda pi t u0 := by
  have hs := reset_slope_bound s q u lambda t u0 kappa hq hu hu0 hkappa
  have he : (lambda * t) * Real.exp (-lambda * t) ≤
      1 - Real.exp (-lambda * t) := by
    simpa [neg_mul] using damped_linear (lambda * t)
  have hkl : 0 ≤ kappa / lambda := div_nonneg hk0 hlambda.le
  have hB : 0 ≤ kappa / (lambda * pi) := by positivity
  have hstep := mul_le_mul_of_nonneg_left he hkl
  have hlower := mul_le_mul_of_nonneg_left
    (reset_mass_lower lambda pi t u0 hu0.1) hB
  calc
    |t * resetSlope s lambda t u0 q u|
        = t * |resetSlope s lambda t u0 q u| := by
      rw [abs_mul, abs_of_nonneg ht]
    _ ≤ t * (kappa * Real.exp (-lambda * t)) :=
      mul_le_mul_of_nonneg_left hs ht
    _ = (kappa / lambda) *
        ((lambda * t) * Real.exp (-lambda * t)) := by
      field_simp [ne_of_gt hlambda]
      <;> ring
    _ ≤ (kappa / lambda) * (1 - Real.exp (-lambda * t)) := hstep
    _ = (kappa / (lambda * pi)) *
        (pi * (1 - Real.exp (-lambda * t))) := by
      field_simp [ne_of_gt hlambda, ne_of_gt hpi]
      <;> ring
    _ ≤ (kappa / (lambda * pi)) * resetMass lambda pi t u0 := hlower

/-- Multiplying time by any fixed nonnegative rate preserves a log-time
score certificate; the rate need not be bounded above. -/
theorem rate_scaled_bound (p dp B r t : ℝ)
    (h : |(r * t) * dp| ≤ B * p) :
    |t * (r * dp)| ≤ B * p := by
  convert h using 1 <;> congr 1 <;> ring

end GTRScore
