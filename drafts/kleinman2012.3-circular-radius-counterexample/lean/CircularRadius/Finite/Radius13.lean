module

public import CircularRadius.Finite.Radius12

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_13 : ∀ j : SystemId, (13 : SystemId) ≠ j →
    (∀ s ∈ system 13, 0 ≤ gap coefficients 13 j s) ∧
    0 < normDifference coefficients 13 j ∧
    normDifference coefficients 13 j ≤ 3 * totalSignal coefficients 13 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
