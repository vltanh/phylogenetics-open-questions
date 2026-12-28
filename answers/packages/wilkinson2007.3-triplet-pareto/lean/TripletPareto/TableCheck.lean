module

public import TripletPareto.SmallCodes

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked_patterns : ∀ M, patterns M = stepPatterns M := by decide +kernel

end
end TripletPareto
