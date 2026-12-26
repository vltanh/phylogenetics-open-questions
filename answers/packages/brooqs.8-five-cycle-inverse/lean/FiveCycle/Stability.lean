import FiveCycle.Inverse

namespace FiveCycle

/-- A weighted two-coordinate bound used in the exact inverse stability estimate. -/
theorem weighted_bound (a b d u s t e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=4) (hd : 8 ≤ d) (hs : |s| ≤ e) (ht : |t| ≤ e)
    (hi : d*u = -(a*s+b*t)) : |u| ≤ e/2 := by
  have hden : 0 ≤ d := by linarith
  have hbound : |a*s+b*t| ≤ 4*e := by
    calc
      |a*s+b*t| ≤ |a*s|+|b*t| := abs_add_le _ _
      _ = a*|s|+b*|t| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*e+b*e := add_le_add (mul_le_mul_of_nonneg_left hs ha)
        (mul_le_mul_of_nonneg_left ht hb)
      _ = 4*e := by rw [← add_mul,hab]
  have heq : d*|u| = |a*s+b*t| := by
    calc
      d*|u| = |d*u| := by rw [abs_mul,abs_of_nonneg hden]
      _ = |a*s+b*t| := by rw [hi,abs_neg]
  have hlarge := mul_le_mul_of_nonneg_right hd (abs_nonneg u)
  rw [heq] at hlarge
  linarith

/-- Global one-half Lipschitz bound for the middle edge and the mixed outer edge. -/
theorem collapsed_stability (y w y' w' e : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hy0' : 0 ≤ y') (hy1' : y' ≤ 1) (hw0' : 0 ≤ w') (hw1' : w' ≤ 1)
    (hS : |(1-y)*(3+w)-(1-y')*(3+w')| ≤ e)
    (hT : |(3+y)*(1-w)-(3+y')*(1-w')| ≤ e) :
    |y-y'| ≤ e/2 ∧ |w-w'| ≤ e/2 := by
  constructor
  · apply weighted_bound (3+(y+y')/2) (1-(y+y')/2)
      (8+2*(y+y'+w+w')) (y-y')
      ((1-y)*(3+w)-(1-y')*(3+w'))
      ((3+y)*(1-w)-(3+y')*(1-w')) e
    · linarith
    · linarith
    · ring
    · linarith
    · exact hS
    · exact hT
    · ring
  · apply weighted_bound (1-(w+w')/2) (3+(w+w')/2)
      (8+2*(y+y'+w+w')) (w-w')
      ((1-y)*(3+w)-(1-y')*(3+w'))
      ((3+y)*(1-w)-(3+y')*(1-w')) e
    · linarith
    · linarith
    · ring
    · linarith
    · exact hS
    · exact hT
    · ring

end FiveCycle
