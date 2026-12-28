import RadiusNonuniqueness.Finite.WitnessBounds

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem witness_runnerups :
    (∃ u : TreeId, u ≠ witnessT ∧ integerScore base u witnessData = 284) ∧
    (∃ u : TreeId, u ≠ witnessU ∧ integerScore mixture u witnessData = 1754) := by
  rw [← base_table_correct, ← mixture_table_correct]
  decide +kernel

end RadiusNonuniqueness
