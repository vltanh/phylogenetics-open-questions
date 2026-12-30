module

public import PIPProfileGibbs.Defs
import all PIPProfileGibbs.Defs

public section

open scoped BigOperators
open PIPProfileGibbs Set MeasureTheory

namespace PIPProfileGibbsChallenge

/-- Algebraic simplification of the Gamma integral in equation (2). -/
theorem gamma_factorial_reduction (beta rate : ℝ) (hb : 0 < beta)
    (hr : 0 < rate) (r n : ℕ) :
    factorialFactor beta rate r n =
      (beta / rate) ^ (r + 1) * ((n + r).choose r : ℝ) / rate ^ n := by
  rw [Nat.cast_choose ℝ (Nat.le_add_left r n), Nat.add_sub_cancel_right]
  unfold factorialFactor
  rw [div_pow, show n + r + 1 = n + (r + 1) by omega, pow_add]
  have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Integrating the unnormalized insertion-rate power at a positive rate. -/
theorem rate_power_integral (rate : ℝ) (hr : 0 < rate) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(rate * t))) =
      (k.factorial : ℝ) / rate ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (by positivity) hr
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, div_pow, Nat.cast_one, one_pow] at h
  rw [h]
  ring

/-- The insertion-rate integral with the Gamma prior constant and Poisson factorial. -/
theorem gamma_rate_collapse (beta rate : ℝ) (hb : 0 < beta)
    (hr : 0 < rate) (r n : ℕ) :
    (∫ t : ℝ in Ioi 0,
      (beta ^ (r + 1) / ((r.factorial : ℝ) * n.factorial)) *
        (t ^ (n + r) * Real.exp (-(rate * t)))) =
      (beta / rate) ^ (r + 1) * ((n + r).choose r : ℝ) / rate ^ n := by
  rw [integral_const_mul, rate_power_integral rate hr]
  rw [← gamma_factorial_reduction beta rate hb hr]
  unfold factorialFactor
  ring

/-- The conditional Gamma restoration density has total mass one. -/
theorem gamma_restoration_normalization (rate : ℝ) (hr : 0 < rate) (k : ℕ) :
    (∫ t : ℝ in Ioi 0,
      (rate ^ (k + 1) / (k.factorial : ℝ)) *
        (t ^ k * Real.exp (-(rate * t)))) = 1 := by
  rw [integral_const_mul, rate_power_integral rate hr]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Counting path-column and outside marks gives the multiplier in equation (4). -/
theorem marked_path_total (outside width r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), width.choose j * (outside + r).choose (r - j)) =
      (outside + width + r).choose r := by
  rw [show outside + width + r = width + (outside + r) by omega,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Finite-fiber detailed balance before the conditional Gamma restoration draw. -/
theorem within_fiber_balance {State Fiber : Type*} [Fintype State] [DecidableEq Fiber]
    (block : State → Fiber) (weight : State → ℝ) (s t : State) :
    weight s * heatBath block weight s t = weight t * heatBath block weight t s := by
  by_cases h : block s = block t
  · simp only [heatBath, h, ite_true]
    ring
  · simp [heatBath, h, Ne.symm h]

/-- The collapsed transition is normalized on each nonzero fiber. -/
theorem within_fiber_normalization {State Fiber : Type*} [Fintype State] [DecidableEq Fiber]
    (block : State → Fiber) (weight : State → ℝ) (s : State)
    (hs : fiberMass block weight (block s) ≠ 0) :
    ∑ t, heatBath block weight s t = 1 := by
  simp only [heatBath, eq_comm (a := block s)]
  rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self hs

end PIPProfileGibbsChallenge
