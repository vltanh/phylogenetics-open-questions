import NNINeighborhoods.CoreDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace NNINeighborhoods

/- Generated literal graph data. All closed proofs are uncompiled drafts. -/
def trees4 : Array (List ℕ) := #[
  [6],
  [10],
  [12]
]

def neighbors4 : Array (List ℕ) := #[
  [1, 2],
  [0, 2],
  [0, 1]
]

def labels1 : Array ℕ := #[
  0, 1, 1
]

def coreData1 : FiniteGraphData :=
  ⟨neighbors4, 0, labels1⟩

end NNINeighborhoods
