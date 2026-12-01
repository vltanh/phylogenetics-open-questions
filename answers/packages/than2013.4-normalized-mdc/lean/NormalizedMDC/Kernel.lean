module

public import NormalizedMDC.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace NormalizedMDC

/-- The three-lineage probabilities, counted over the three possible first pairs, sum to one. -/
theorem three_lineage_mass (Y : ℝ) :
    Y^3 + 3*((Y-Y^3)/2) + 3*((2-3*Y+Y^3)/6) = 1 := by ring

/-- Every coefficient in the finite MSC event mixture is nonnegative. -/
theorem branch_weights_nonneg (X Y : ℝ) (hX : 0 ≤ X) (hX1 : X ≤ 1)
    (hY : 0 ≤ Y) (hY1 : Y ≤ 1) :
    0 ≤ (1-X)*(1-Y) ∧ 0 ≤ (1-X)*Y ∧ 0 ≤ X*Y^3 ∧
      0 ≤ X*(Y-Y^3)/2 ∧ 0 ≤ X*(2-3*Y+Y^3)/6 := by
  have hx : 0 ≤ 1-X := by linarith
  have hy : 0 ≤ 1-Y := by linarith
  have hy2 : Y^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-Y by linarith) (show 0 ≤ 1+Y by linarith)]
  have hmid : 0 ≤ Y-Y^3 := by nlinarith [mul_nonneg hY (show 0 ≤ 1-Y^2 by linarith)]
  have hlast : 0 ≤ 2-3*Y+Y^3 := by
    have hh : 0 ≤ (1-Y)^2*(Y+2) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  exact ⟨mul_nonneg hx hy, mul_nonneg hx hY, by positivity, by positivity, by positivity⟩

end NormalizedMDC
