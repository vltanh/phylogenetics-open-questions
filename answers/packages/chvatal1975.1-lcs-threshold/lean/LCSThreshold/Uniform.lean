module
public import LCSThreshold.Grid
public import LCSThreshold.Exact
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical


theorem grid_log (n : ℕ) (hn : 335544320 ≤ n) :
    Real.log (((n/2561 : ℕ) : ℝ)+1) ≤ 12 + (n:ℝ)/335544320 - 1 := by
  have low : (335544320:ℝ) ≤ n := by exact_mod_cast hn
  have div : ((n/2561 : ℕ) : ℝ)*2561 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n 2561
  have upper : ((n/2561 : ℕ) : ℝ)+1 ≤ 2^17*((n:ℝ)/335544320) := by
    linarith only [low,div]
  refine (Real.log_le_log (by positivity) upper).trans ?_
  have pos : 0 < (n:ℝ)/335544320 := by linarith
  rw [Real.log_mul (by norm_num) pos.ne', Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos pos]

theorem uniform_witness (n : ℕ) (hn : 335544320 ≤ n)
    (rule : drift n (n-24) (429603489/2^30) 32) :
    (800001:ℝ)/1000000 < normalizedExpectation n := by
  have le : 24 ≤ n := by omega
  have low : (335544320:ℝ) ≤ n := by exact_mod_cast hn
  have h := accumulate _ _ rule
  rw [Nat.cast_sub le] at h
  push_cast at h
  have g := grid_bound n 1280 (1/2650) (by norm_num)
  have e := grid_log n hn
  unfold normalizedExpectation
  apply (lt_div_iff₀ (by linarith)).mpr
  norm_num [div_eq_mul_inv] at h e g ⊢
  linarith only [low,h,g,e]

end LCSThreshold
