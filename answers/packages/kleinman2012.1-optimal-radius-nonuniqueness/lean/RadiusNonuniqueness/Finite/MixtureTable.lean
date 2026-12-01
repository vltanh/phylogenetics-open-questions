import RadiusNonuniqueness.Finite.BaseTable

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

theorem mixture_table_correct : tableCoefficients mixtureTable = mixture := by
  funext t p
  revert p
  fin_cases t <;> decide +kernel

end RadiusNonuniqueness
