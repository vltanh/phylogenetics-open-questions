module

public import FullTripletDP.Bounds

@[expose] public section

namespace FullTripletDP

set_option maxRecDepth 50000
set_option maxHeartbeats 0

/-- The literal probes are simple acyclic binary networks with at most
two reticulations. Each selected parent assignment is a rooted tree. -/
theorem probe_graph_certificate :
    probes.all probeShape = true ∧ probes.all probeSwitchings = true := by
  decide

/-- Exact excess multiplicities, computed from all ordinary switchings. -/
theorem coefficient_certificate : probes.map probeTable = expectedTables := by
  decide

end FullTripletDP
