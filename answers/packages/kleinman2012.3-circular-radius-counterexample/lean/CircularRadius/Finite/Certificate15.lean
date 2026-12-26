module

public import CircularRadius.Finite.Certificate14

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem radius_pair_attained :
    normDifference coefficients witnessS witnessU = 12 ∧
    totalSignal coefficients witnessS witnessU = 4 := by
  rw [← coefficient_table_correct]
  decide +kernel

end CircularRadius
