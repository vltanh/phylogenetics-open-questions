module
public import SideSTAR.Witness
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SideSTAR
open Finset
open scoped Classical

theorem exchange :
    ((1:ℝ)/6)*(1+2/3) + (5/6)*(1/3) = 5/9 ∧
    cross (3/4) (3/4) = -7/16 ∧ cross (3/4) (1/2) = -3/8 ∧
    cross (1/2) (1/2) = -11/36 ∧
    -(5/16*1+7/16*(1+2/3)+3/16*(1+2/3+1/2)) = (-139:ℝ)/96 := by
  norm_num [cross]

theorem doubletons :
    let a : ℝ := -7/16
    let b : ℝ := -3/8
    let c : ℝ := -11/36
    let d : ℝ := -139/96
    let s := a+4*b
    let t := d+2*b+2*c
    let B := join b b d
    let C := join c c d
    let S := a+2*b+B
    let T := d+2*b+C
    let U := 2*B+2*C
    let H := a+2*B
    let J := 2*B+join C C d
    d < a ∧ a < b ∧ b < c ∧
    q 6 d t t = -25/144 ∧ q 6 a s s = 17/8 ∧
    17/8 < q 6 b s t ∧ 17/8 < q 6 c t t ∧
    q 5 d T T = -113/144 ∧ q 5 B S U = 101/288 ∧
    101/288 < q 5 a S S ∧ 101/288 < q 5 b S T ∧ 101/288 < q 5 C T U ∧
    q 4 B H J = -101/72 ∧ q 4 a H H - q 4 B H J = 1/144 := by
  norm_num [q, join]

theorem errorBudget :
    4*(2*Real.exp (-20)+2/10^8) < 1/10^6 ∧
    2*(3/2)^2*14*(1/(10:ℝ)^6) < 1/144 := by
  have b : (5:ℝ)/2 ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) b 20
  rw [← Real.exp_natCast_mul, mul_one] at t
  norm_num at t
  rw [Real.exp_neg]
  constructor
  · have l := inv_anti₀ (by norm_num) t
    norm_num at l
    linarith
  norm_num

end SideSTAR
