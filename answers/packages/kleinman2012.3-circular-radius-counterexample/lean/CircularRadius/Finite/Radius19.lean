module

public import CircularRadius.Finite.Radius18

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_19 : ∀ j : SystemId, (19 : SystemId) ≠ j →
    (∀ s ∈ system 19, 0 ≤ gap coefficients 19 j s) ∧
    0 < normDifference coefficients 19 j ∧
    normDifference coefficients 19 j ≤ 3 * totalSignal coefficients 19 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
