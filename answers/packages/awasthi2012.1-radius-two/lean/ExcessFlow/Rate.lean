module
public import ExcessFlow.Budget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

theorem log_harmonic (m : ℕ) (a : 1 ≤ m) :
    harmonic m ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      norm_num [harmonic]
    have p : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have g := Real.one_sub_inv_le_log_of_pos
      (div_pos (show 0 < (m : ℝ)+1 by positivity) p)
    rw [Real.log_div (by positivity) p.ne',inv_div] at g
    have k : 1 - (m : ℝ) / (m+1) = 1/(m+1) := by
      field_simp
      ring
    rw [k] at g
    have t := ih (by omega)
    unfold harmonic at t ⊢
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [t,g]

theorem logarithmic (d c q h v K r W L : ℝ) (m : ℕ)
    (q0 : 0 ≤ q) (matching : c ≤ 2*q)
    (lengths : h + v ≤ d + q) (crossing : d-c ≤ h)
    (feasible : K ≤ h - (d-c) + 2*v) (nr : 0 ≤ r) (large : r ≤ 4*K)
    (mass : W ≤ 5*K) (one : 1 ≤ m) (letters : (m : ℝ) ≤ (r+1)*(c+q+1))
    (rounding : L ≤ d - c - r + 64 * harmonic m * W) (nc : 0 ≤ c) :
    L ≤ d + 1920*q*(1 + Real.log ((24*q+1)*(3*q+1))) := by
  have a := witness_price d c q h v K matching lengths crossing feasible
  have h1 : (m : ℝ) ≤ (24*q+1)*(3*q+1) := by
    exact letters.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have h2 := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast one) h1
  have l := (log_harmonic m one).trans (add_le_add_right h2 1)
  have m0 := harmonic_pos m one
  have g := mul_le_mul_of_nonneg_left (show W ≤ 30*q by linarith only [mass,a])
    (show 0 ≤ harmonic m by linarith only [m0])
  linarith only [g,mul_le_mul_of_nonneg_left l q0,nc,nr,rounding]

end ExcessFlow
