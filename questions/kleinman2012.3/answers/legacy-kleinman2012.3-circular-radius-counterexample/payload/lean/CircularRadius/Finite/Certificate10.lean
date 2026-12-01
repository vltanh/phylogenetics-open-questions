module

public import CircularRadius.Finite.Certificate09

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem normalized_strict_consistency : NormalizedStrictlyConsistent coefficients := by
  unfold NormalizedStrictlyConsistent
  rw [← coefficient_table_correct]
  intro i s
  fin_cases i <;> fin_cases s <;> decide +kernel

end CircularRadius
