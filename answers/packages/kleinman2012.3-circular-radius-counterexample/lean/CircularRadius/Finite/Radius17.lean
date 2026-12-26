module

public import CircularRadius.Finite.Radius16

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_17 : ∀ j : SystemId, (17 : SystemId) ≠ j →
    (∀ s ∈ system 17, 0 ≤ gap coefficients 17 j s) ∧
    0 < normDifference coefficients 17 j ∧
    normDifference coefficients 17 j ≤ 3 * totalSignal coefficients 17 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
