module
public import GeodesicSharing.Octahedron
@[expose] public noncomputable section

namespace GeodesicSharing
open scoped NNReal ENNReal

theorem extended_optimum (D : SplitData)
    (h : ∀ c ∈ blocks (hamming D.w) (underlying D.X (hamming D.w)),
      (c.card ≤ 2 ∨ ∃ x ∈ D.X, star x c) ∨
      (tiled D.X c ∧ doubleLoad (hamming D.w) c)) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs D.X) G ∧
      len G = opt (hamming D.w) (pairs D.X) := by
  apply skeleton_of_local
  intro c i
  rcases h c i with a|⟨a,b⟩
  · exact small_routes D c ((block_sub i).trans underlying_sub) a
  exact (triangle_optimum D c a b).1

end GeodesicSharing
