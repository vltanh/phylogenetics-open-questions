module

public import CircularRadius.Finite.Radius26

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem radius_row_27 : ∀ j : SystemId, (27 : SystemId) ≠ j →
    (∀ s ∈ system 27, 0 ≤ gap coefficients 27 j s) ∧
    0 < normDifference coefficients 27 j ∧
    normDifference coefficients 27 j ≤ 3 * totalSignal coefficients 27 j := by
  rw [← coefficient_table_correct]
  intro j
  fin_cases j <;> decide +kernel

end CircularRadius
