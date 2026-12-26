module
public import QuartetBootstrap.Printed
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

theorem rounding_bound (cost ratio : ℝ) (lo : lowerCost ≤ cost)
    (pos : 0 ≤ ratio) (hi : ratio ≤ upperProduct) :
    ratio * Real.sqrt ratio / Real.exp cost < 7/2 := by
  have a : (4:ℝ)/5 < lowerCost := by norm_num [lowerCost]
  have b : upperProduct < (17:ℝ)/5 := by norm_num [upperProduct]
  have h : 9/5 < Real.exp cost := by linarith [Real.add_one_le_exp cost]
  have h3 : ratio^3 < ((17:ℝ)/5)^3 :=
    pow_lt_pow_left₀ (hi.trans_lt b) pos (by decide)
  have x : (ratio * Real.sqrt ratio)^2 = ratio^3 := by
    rw [mul_pow,Real.sq_sqrt pos]
    ring
  have y : ratio * Real.sqrt ratio < 7/2 * (9/5) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    linarith
  rw [div_lt_iff₀ (Real.exp_pos _)]
  linarith

end QuartetBootstrap
