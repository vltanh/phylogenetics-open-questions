module

public import CircularRadius.Finite.Certificate06

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators
attribute [local instance] fintypePerm

namespace CircularRadius

theorem genuinely_cyclic : ∀ i : SystemId, ∃ s t : Fin 16,
    s.val ∈ system i ∧ t.val ∈ system i ∧
    (s.val &&& t.val) ≠ 0 ∧ (s.val &&& t.val) ≠ s.val ∧
    (s.val &&& t.val) ≠ t.val := by
  decide +kernel

end CircularRadius
