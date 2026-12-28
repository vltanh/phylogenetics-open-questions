module

public import CircularRadius.Finite.Tours

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem enumeration_complete :
    (Finset.univ.image system = orbit) ∧ Function.Injective system := by
  constructor
  · rw [orbit, permutation_universe]
    decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel

end CircularRadius
