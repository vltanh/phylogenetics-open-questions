module

public import CircularRadius.Finite.Radius06

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_7 : ∀ j : SystemId, (7 : SystemId) ≠ j →
    (∀ s ∈ system 7, 0 ≤ gap coefficients 7 j s) ∧
    0 < normDifference coefficients 7 j ∧
    normDifference coefficients 7 j ≤ 3 * totalSignal coefficients 7 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
