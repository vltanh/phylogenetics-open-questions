import Mathlib

/-!
Explicit scalar comparison for the constant-site padding counterexample.
This module is independent of the quartet likelihood calculations.  All estimates
are finite inequalities: no asymptotic approximation is assumed.
Draft source audit only; Lean compilation has not been run.
-/

namespace Padding

open Filter

noncomputable def largeUpper (_m N : ℕ) : ℝ := (4999 / 5000 : ℝ) ^ N

noncomputable def smallUpper (m N : ℕ) : ℝ :=
  (4 / 3125 : ℝ) ^ m * (201 / 200 : ℝ) ^ (5 * m + 1) *
    (((5 * m + 1 : ℕ) : ℝ) / ((999 / 1000 : ℝ) * (N : ℝ))) ^ (5 * m + 1) *
    Real.exp (-((5 * m + 1 : ℕ) : ℝ))

noncomputable def lowerWitness (m N : ℕ) : ℝ :=
  4 * (16 : ℝ) ^ m * ((m : ℝ) / (N : ℝ)) ^ (5 * m + 2) *
    (1 - 2 * (m : ℝ) / (N : ℝ)) ^ (2 * N + 4 * m) *
    (1 - (m : ℝ) / (N : ℝ)) ^ (N + 3 * m + 1)

theorem power_padding_bound (m : ℕ) (hm : 100 ≤ m) :
    40000 * m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      rw [pow_succ (2 : ℕ) n]
      nlinarith

theorem log_one_sub_lower {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 50) :
    -(50 / 49 : ℝ) * z ≤ Real.log (1 - z) := by
  have hp : 0 < 1 - z := by linarith
  have hi : 1 / (1 - z) ≤ 1 + (50 / 49 : ℝ) * z := by
    apply (div_le_iff₀ hp).2
    have hprod := mul_nonneg hz (show 0 ≤ 1 - 50 * z by linarith)
    nlinarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  rw [one_div] at hi
  linarith

private theorem log_four : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

private theorem log_sixteen : Real.log (16 : ℝ) = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num

private theorem log_3125 : Real.log (3125 : ℝ) = 5 * Real.log 5 := by
  rw [show (3125 : ℝ) = 5 ^ 5 by norm_num, Real.log_pow]
  norm_num

private theorem log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

theorem lowerWitness_pos (m N : ℕ) (hm : 1 ≤ m) (hN : 0 < N)
    (hq : (m : ℝ) / (N : ℝ) ≤ 1 / 100) : 0 < lowerWitness m N := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have h1 : 0 < 1 - (m : ℝ) / (N : ℝ) := by linarith
  have h2 : 0 < 1 - 2 * (m : ℝ) / (N : ℝ) := by linarith
  unfold lowerWitness
  positivity

theorem smallUpper_pos (m N : ℕ) (hN : 0 < N) : 0 < smallUpper m N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk : 0 < ((5 * m + 1 : ℕ) : ℝ) := by positivity
  unfold smallUpper
  positivity

theorem log_lowerWitness_bound (m N : ℕ) (hm : 1 ≤ m) (hN : 0 < N)
    (hq : (m : ℝ) / (N : ℝ) ≤ 1 / 100) :
    Real.log 4 + (m : ℝ) * Real.log 16 + (5 * (m : ℝ) + 2) *
      (Real.log (m : ℝ) - Real.log (N : ℝ)) - (21 / 4 : ℝ) * m ≤
      Real.log (lowerWitness m N) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  let q : ℝ := (m : ℝ) / (N : ℝ)
  have hq0 : 0 ≤ q := le_of_lt (div_pos hm0 hN0)
  have hq1 : q ≤ 1 / 100 := hq
  have hp1 : 0 < 1 - q := by linarith
  have hp2 : 0 < 1 - 2 * q := by linarith
  have hp2' : 0 < 1 - 2 * (m : ℝ) / (N : ℝ) := by
    change 0 < 1 - 2 * ((m : ℝ) / (N : ℝ)) at hp2
    simpa only [mul_div_assoc] using hp2
  have hNq : (N : ℝ) * q = m := by
    dsimp [q]
    field_simp [hN0.ne']
  have hlog1 := log_one_sub_lower hq0 (show q ≤ 1 / 50 by linarith)
  have hlog2 := log_one_sub_lower (show 0 ≤ 2 * q by positivity)
    (show 2 * q ≤ 1 / 50 by linarith)
  have hmul1 := mul_le_mul_of_nonneg_left hlog1
    (show (0 : ℝ) ≤ (N : ℝ) + 3 * (m : ℝ) + 1 by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hlog2
    (show (0 : ℝ) ≤ 2 * (N : ℝ) + 4 * (m : ℝ) by positivity)
  have hsmall : (11 * (m : ℝ) + 1) * q ≤ (3 / 25 : ℝ) * m := by
    have h := mul_le_mul_of_nonneg_left hq1
      (show (0 : ℝ) ≤ 11 * (m : ℝ) + 1 by positivity)
    nlinarith
  have hcorr : -(21 / 4 : ℝ) * m ≤
      (2 * (N : ℝ) + 4 * (m : ℝ)) * Real.log (1 - 2 * q) +
      ((N : ℝ) + 3 * (m : ℝ) + 1) * Real.log (1 - q) := by
    nlinarith [hNq]
  have hformula : Real.log (lowerWitness m N) =
      Real.log 4 + (m : ℝ) * Real.log 16 + (5 * (m : ℝ) + 2) *
        (Real.log (m : ℝ) - Real.log (N : ℝ)) +
      (2 * (N : ℝ) + 4 * (m : ℝ)) * Real.log (1 - 2 * q) +
      ((N : ℝ) + 3 * (m : ℝ) + 1) * Real.log (1 - q) := by
    unfold lowerWitness
    have hp1' : 0 < 1 - (m : ℝ) / (N : ℝ) := hp1
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Real.log_div hm0.ne' hN0.ne']
    push_cast
    dsimp [q]
    ring
  rw [hformula]
  linarith

theorem log_smallUpper_bound (m N : ℕ) (hm : 1 ≤ m) (hN : 0 < N) :
    Real.log (smallUpper m N) ≤
      (m : ℝ) * Real.log 4 + (5 * (m : ℝ) + 1) *
        (Real.log (m : ℝ) - Real.log (N : ℝ)) - 5 * m +
      Real.log 5 + 1 / 5 + (4 / 111 : ℝ) * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  let k : ℝ := 5 * (m : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hca : Real.log (201 / 200 : ℝ) - Real.log (999 / 1000 : ℝ) ≤
      2 / 333 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (201 / 200 : ℝ) / (999 / 1000 : ℝ) by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h ⊢
    exact h
  have hca' := mul_le_mul_of_nonneg_left hca hk.le
  have hratio : k * (2 / 333 : ℝ) ≤ (4 / 111 : ℝ) * m := by
    dsimp [k]
    nlinarith
  have hkl : Real.log k - (Real.log 5 + Real.log (m : ℝ)) ≤
      1 / (5 * (m : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos hk (show 0 < 5 * (m : ℝ) by positivity))
    rw [Real.log_div hk.ne' (by positivity),
      Real.log_mul (by norm_num) hm0.ne'] at h
    have he : k / (5 * (m : ℝ)) - 1 = 1 / (5 * (m : ℝ)) := by
      dsimp [k]
      field_simp [hm0.ne']
      ring
    rwa [he] at h
  have hkl' := mul_le_mul_of_nonneg_left hkl hk.le
  have hrat : k * (1 / (5 * (m : ℝ))) ≤ (6 / 5 : ℝ) := by
    have h : k / (5 * (m : ℝ)) ≤ (6 / 5 : ℝ) := by
      apply (div_le_iff₀ (show 0 < 5 * (m : ℝ) by positivity)).2
      dsimp [k]
      nlinarith
    simpa only [div_eq_mul_inv, one_mul] using h
  have hformula : Real.log (smallUpper m N) =
      (m : ℝ) * (Real.log 4 - 5 * Real.log 5) +
      k * Real.log (201 / 200 : ℝ) +
      k * (Real.log k - Real.log (999 / 1000 : ℝ) - Real.log (N : ℝ)) - k := by
    unfold smallUpper
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Real.log_exp]
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hN0.ne', log_3125]
    push_cast
    dsimp [k]
    ring
  rw [hformula]
  dsimp [k] at *
  nlinarith

theorem log_largeUpper_bound (m N : ℕ) :
    Real.log (largeUpper m N) ≤ -(N : ℝ) / 5000 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4999 / 5000 by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ N by positivity)
  unfold largeUpper
  rw [Real.log_pow]
  nlinarith

theorem scalar_separation (m : ℕ) (hm : 100 ≤ m) :
    max (largeUpper m (2 ^ m)) (smallUpper m (2 ^ m)) <
      lowerWitness m (2 ^ m) := by
  let N : ℕ := 2 ^ m
  have hm1 : 1 ≤ m := by omega
  have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hN : 0 < N := by dsimp [N]; positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (40000 : ℝ) * (m : ℝ) ^ 2 ≤ N := by
    exact_mod_cast power_padding_bound m hm
  have hq : (m : ℝ) / (N : ℝ) ≤ 1 / 100 := by
    apply (div_le_iff₀ hNR).2
    nlinarith
  have hlogN : Real.log (N : ℝ) = (m : ℝ) * Real.log 2 := by
    dsimp [N]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hmLog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hlog2lo := log_two_lower
  have hlog2hi := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hlog5hi := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
  have hlog4pos : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog16pos : 0 ≤ Real.log (16 : ℝ) := Real.log_nonneg (by norm_num)
  have hlower := log_lowerWitness_bound m N hm1 hN hq
  have hupper := log_smallUpper_bound m N hm1 hN
  have hmul2 := mul_le_mul_of_nonneg_left hlog2lo hm0.le
  have hsmall : Real.log (smallUpper m N) < Real.log (lowerWitness m N) := by
    rw [log_four, log_sixteen, hlogN] at hupper hlower
    nlinarith
  have hlarge := log_largeUpper_bound m N
  have hlogNhi : Real.log (N : ℝ) ≤ m := by
    rw [hlogN]
    have h := mul_le_mul_of_nonneg_left hlog2hi hm0.le
    nlinarith
  have hrel : -(m : ℝ) ≤ Real.log (m : ℝ) - Real.log (N : ℝ) := by linarith
  have hrelmul := mul_le_mul_of_nonneg_left hrel
    (show (0 : ℝ) ≤ 5 * (m : ℝ) + 2 by positivity)
  have h16mul := mul_nonneg hm0.le hlog16pos
  have hVrough : -6 * (m : ℝ) ^ 2 ≤ Real.log (lowerWitness m N) := by
    nlinarith
  have hlarge' : Real.log (largeUpper m N) < Real.log (lowerWitness m N) := by
    nlinarith
  have hVpos := lowerWitness_pos m N hm1 hN hq
  have hLpos : 0 < largeUpper m N := by unfold largeUpper; positivity
  have hSpos := smallUpper_pos m N hN
  exact max_lt ((Real.log_lt_log_iff hLpos hVpos).mp hlarge')
    ((Real.log_lt_log_iff hSpos hVpos).mp hsmall)

/-- The chosen padding counts eventually exceed every fixed polynomial bound
in the block count. The original alignment length is `4*m+1`. -/
theorem eventually_polynomial_lt_padding (C : ℝ) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ d < (2 : ℝ) ^ m := by
  have hlim : Tendsto (fun m : ℕ => C * ((m : ℝ) ^ d / (2 : ℝ) ^ m))
      atTop (nhds 0) := by
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => C) atTop (nhds C)).mul
        (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2))
    simpa only [mul_zero] using h
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with m hm
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  have hfrac : C * (m : ℝ) ^ d / (2 : ℝ) ^ m < 1 := by
    simpa only [mul_div_assoc] using hm
  have h := (div_lt_iff₀ hpos).mp hfrac
  simpa only [one_mul] using h

end Padding
