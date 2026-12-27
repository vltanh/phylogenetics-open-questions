import NNINeighborhoods.CoreDefs

namespace NNINeighborhoods

/-- Indexed tables are stored in fixed-width, little-endian blocks. -/
def readField (words : ℕ → ℕ) (width block i : ℕ) : ℕ :=
  (words (i / block) >>> (i % block * width)) &&& (2 ^ width - 1)

def table {α : Type} (N : ℕ) (f : ℕ → α) : Array α :=
  ((List.range N).map f).toArray

def tableGraph (N : ℕ) (R : ℕ → List ℕ) (s : ℕ) (L : ℕ → ℕ) : FiniteGraphData :=
  ⟨table N R, s, table N L⟩

end NNINeighborhoods
