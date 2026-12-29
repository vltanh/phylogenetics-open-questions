module

public import SpectralRecovery.Funnels

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

namespace Funnel

open Vertex

/-- `lem:witness` Rooted binary incidence, acyclic ranks, valid durations, an internal spanning cycle and the reticulation counts of the witnesses. -/
theorem witnesses :
    check false false = true ∧ level false = 1 ∧
    check true true = true ∧ check true false = true ∧ level true = 3 := by
  decide

end Funnel

end
end SpectralRecovery
