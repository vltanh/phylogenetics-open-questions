import RadiusNonuniqueness.Enumeration
import RadiusNonuniqueness.Data

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

def tableCoefficients (rows : TreeId → Fin 36 → ℤ) : Coefficients :=
  fun t p => rows t ⟨6 * p.1.val + p.2.val, by omega⟩

end RadiusNonuniqueness
