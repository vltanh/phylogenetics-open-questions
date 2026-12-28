module

public import CircularRadius.Finite.Certificate16

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem weight_minima_attained :
    (∃ s : Fin 16, s.val ∈ system witnessS ∧ weightsS3 s.val = 3) ∧
    (∃ s : Fin 16, s.val ∈ system witnessU ∧ weightsU3 s.val = 3) := by
  decide +kernel

end CircularRadius
