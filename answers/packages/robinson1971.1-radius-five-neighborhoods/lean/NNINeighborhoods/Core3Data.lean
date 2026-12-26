import NNINeighborhoods.CoreDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 2400000
namespace NNINeighborhoods

/- Literal graph data for the finite NNI certificates. -/
noncomputable def trees3 : Array (List ℕ) := #[
  []
]

noncomputable def neighbors3 : Array (List ℕ) := #[
  []
]

noncomputable def labels0 : Array ℕ := #[
  0
]

noncomputable def coreData0 : FiniteGraphData :=
  ⟨neighbors3, 0, labels0⟩

end NNINeighborhoods
