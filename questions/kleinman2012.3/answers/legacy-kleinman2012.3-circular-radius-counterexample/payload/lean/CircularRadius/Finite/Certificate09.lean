module

public import CircularRadius.Finite.Certificate08

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem canonical_coefficient_identity : ∀ (i : SystemId) (p : Coord),
    (coefficients i p : ℚ) / 8 = canonicalCoefficient i p := by
  intro i p
  unfold canonicalCoefficient coefficients
  rw [tour_counts.2 i]
  norm_num

end CircularRadius
