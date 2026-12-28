import RadiusNonuniqueness.Finite.KleinmanIdentity

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem split_consistency : FConsistent := by
  unfold FConsistent
  rw [← mixture_table_correct]
  intro t
  fin_cases t <;> decide +kernel

end RadiusNonuniqueness
