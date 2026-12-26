import NNINeighborhoods.CoreDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 2400000
namespace NNINeighborhoods

/- Literal graph data for the finite NNI certificates. -/
noncomputable def trees4 : Array (List ℕ) := #[
  [6],
  [10],
  [12]
]

noncomputable def neighbors4 : Array (List ℕ) := #[
  [1, 2],
  [0, 2],
  [0, 1]
]

noncomputable def labels1 : Array ℕ := #[
  0, 1, 1
]

noncomputable def coreData1 : FiniteGraphData :=
  ⟨neighbors4, 0, labels1⟩

end NNINeighborhoods
