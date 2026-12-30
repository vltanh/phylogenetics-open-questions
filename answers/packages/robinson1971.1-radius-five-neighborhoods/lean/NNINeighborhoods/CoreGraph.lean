import NNINeighborhoods.CoreDefs
import NNINeighborhoods.Certificate
namespace NNINeighborhoods

/-- Row conditions imply the source, edge, and descent properties of a distance certificate. -/
theorem rows_give_distance_certificate (g : FiniteGraphData) (h : RowConditions g) :
    DistanceCertificate (graphStep g) ⟨g.source, h.1⟩ (graphLevel g) := by
  constructor
  · exact h.2.2.1
  · intro i hi
    apply Fin.ext
    exact (h.2.2.2 i).1 hi
  · intro i j hij
    exact ((h.2.2.2 i).2.1 j.val hij).2
  · intro i hi
    obtain ⟨j, hj, heq⟩ := (h.2.2.2 i).2.2 hi
    have hb := ((h.2.2.2 i).2.1 j hj).1
    exact ⟨⟨j, hb⟩, hj, heq⟩

end NNINeighborhoods
