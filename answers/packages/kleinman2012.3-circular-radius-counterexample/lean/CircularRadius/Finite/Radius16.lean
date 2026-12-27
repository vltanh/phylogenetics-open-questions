module

public import CircularRadius.Finite.Radius15

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_16 : ∀ j : SystemId, (16 : SystemId) ≠ j →
    (∀ s ∈ system 16, 0 ≤ gap coefficients 16 j s) ∧
    0 < normDifference coefficients 16 j ∧
    normDifference coefficients 16 j ≤ 3 * totalSignal coefficients 16 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
