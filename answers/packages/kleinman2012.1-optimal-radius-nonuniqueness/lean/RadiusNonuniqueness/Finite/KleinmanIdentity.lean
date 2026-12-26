import RadiusNonuniqueness.Finite.MixtureTable

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

/-- Exact verification of source equation (3.9), not an assumption that the
restriction mixture belongs to the class under investigation. -/
theorem kleinman_identity :
    ∀ (t : TreeId) (p : Coord),
      (mixture t p : ℚ) / 16 = kleinmanCoefficient (topology t) p := by
  intro t
  fin_cases t <;> decide +kernel

end RadiusNonuniqueness
