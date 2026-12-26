module

public import GalledTreeChild.Defs

public section

namespace GalledTreeChild

/-- Each component contributes at least one genuine leaf to the coefficient. -/
theorem powerCoeff_zero_of_lt (h n k : ℕ) (hn : n < h) :
    powerCoeff h n k = 0 := by
  induction h generalizing n k with
  | zero => omega
  | succ h ih =>
    rw [powerCoeff]
    apply Finset.sum_eq_zero
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    apply Finset.sum_eq_zero
    intro b _
    rw [ih (n - a) (k - b) (by omega), mul_zero]

/-- The coefficient formula vanishes when the reticulation count reaches the leaf count. -/
theorem formula_zero_of_le (n k : ℕ) (hn : n ≤ k) :
    formula n k = 0 := by
  rw [formula, powerCoeff_zero_of_lt (k + 1) n k (by omega), mul_zero]

end GalledTreeChild
