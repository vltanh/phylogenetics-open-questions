import NNINeighborhoods.CoreDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 2400000
namespace NNINeighborhoods

/- Literal graph data for the finite NNI certificates. -/
noncomputable def trees5 : Array (List ℕ) := #[
  [6, 14],
  [18, 22],
  [20, 22],
  [6, 24],
  [6, 22],
  [10, 14],
  [18, 26],
  [10, 20],
  [24, 26],
  [10, 26],
  [12, 14],
  [12, 18],
  [20, 28],
  [24, 28],
  [12, 28]
]

noncomputable def neighbors5 : Array (List ℕ) := #[
  [5, 10, 4, 3],
  [4, 2, 6, 11],
  [4, 1, 7, 12],
  [8, 13, 0, 4],
  [1, 2, 0, 3],
  [0, 10, 9, 7],
  [9, 8, 1, 11],
  [2, 12, 5, 9],
  [9, 6, 3, 13],
  [6, 8, 5, 7],
  [0, 5, 11, 14],
  [1, 6, 10, 14],
  [14, 13, 2, 7],
  [14, 12, 3, 8],
  [12, 13, 10, 11]
]

noncomputable def labels2 : Array ℕ := #[
  0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 1, 2, 3, 2, 2
]

noncomputable def coreData2 : FiniteGraphData :=
  ⟨neighbors5, 0, labels2⟩

end NNINeighborhoods
