module

public import CircularRadius.Finite.Certificate15

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem witness_systems :
    nontrivialSystem witnessS = {3, 7, 12} ∧
    nontrivialSystem witnessU = {3, 12, 14} := by decide +kernel

end CircularRadius
