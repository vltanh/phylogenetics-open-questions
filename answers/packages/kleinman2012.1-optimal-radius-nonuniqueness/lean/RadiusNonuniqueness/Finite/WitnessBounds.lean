import RadiusNonuniqueness.Finite.WitnessTopologies

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem witness_integer_bounds :
    integerScore base witnessT witnessData = 282 ∧
    (∀ u : TreeId, u ≠ witnessT → 284 ≤ integerScore base u witnessData) ∧
    integerScore mixture witnessU witnessData = 1748 ∧
    (∀ u : TreeId, u ≠ witnessU → 1754 ≤ integerScore mixture u witnessData) := by
  rw [← base_table_correct, ← mixture_table_correct]
  decide +kernel

end RadiusNonuniqueness
