module

public import FalseBridge.Graph
public import FalseBridge.Coalescent
public import FalseBridge.Ordering
public import FalseBridge.Projection

@[expose] public section

namespace FalseBridge

/-- The fitted positive support has an internal bridge absent from the
literal network; the true internal bridge remains in the fit. -/
theorem finite_failure :
    internalBridgeSides = [[2,3,4,5]] ∧
    bridgeIndices = {8,13} ∧ interval 13 = {2,4} ∧
    interval 8 = {2,3,4,5} ∧ weights 13 = 1/4 := by
  exact ⟨bridge_certificate, projection_bridges⟩

end FalseBridge
