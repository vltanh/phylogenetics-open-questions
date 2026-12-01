import SplitHexagon.Main

namespace SplitHexagonChallenge
open SplitHexagon

/-- Six corner bitstrings in taxon order. -/
theorem outer_codes :
    ∀ t : Taxon, (outer t).val = outerNat t.val := by
  exact SplitHexagon.outer_codes

/-- All three realizations have exactly twelve or fifteen edges. -/
theorem base_edge_count :
    (edges 0).length = 12 ∧ (edges 1).length = 15 ∧
      (edges 2).length = 15 := by
  exact SplitHexagon.base_edge_count

/-- Each realization has the sharp split-system frontier count. -/
theorem frontier_count : boundary.length = 12 := by
  exact SplitHexagon.frontier_count

/-- Two boundary edges for each incompatible color, one for each trivial color. -/
theorem frontier_color_multiplicities :
    ∀ c : Color, (boundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 3 then 2 else 1 := by
  exact SplitHexagon.frontier_color_multiplicities

/-- Distinct nonconsecutive boundary corners cannot be joined by a split edge. -/
theorem no_outer_chords :
    ∀ i j : Taxon, i ≠ j → adjacentCorners i j = false →
      ∀ k : Mode, ∀ c : Color,
        hasColoredEdge k c (outer i) (outer j) = false := by
  exact SplitHexagon.no_outer_chords

/-- The two omitted cube states alone have three boundary neighbors. -/
theorem only_three_neighbor_centers :
    ∀ v : Fin 8, v.val ∉ cornerCodes →
      (neighborsOf v = 3 ↔ v.val = 2 ∨ v.val = 5) := by
  exact SplitHexagon.only_three_neighbor_centers

/-- There are exactly two three-spoke completions. -/
theorem only_two_center_choices :
    (Finset.univ.filter (fun v : Fin 8 =>
      v.val ∉ cornerCodes ∧ neighborsOf v = 3)) = {2,5} := by
  exact SplitHexagon.only_two_center_choices

/-- An edge changes its own split bit and no other split bit. -/
theorem color_separation :
    ∀ k : Mode, ∀ e : Edge, e ∈ edges k →
      side e.2.2 e.1 ≠ side e.2.2 e.2.1 ∧
      (∀ c : Color, c ≠ e.2.2 → side c e.1 = side c e.2.1) := by
  exact SplitHexagon.color_separation

/-- Deleting a color gives precisely the prescribed two split components. -/
theorem cut_partitions :
    ∀ k : Mode, ∀ c : Color, ∀ a b : Node,
      active k a = true → active k b = true →
      (b ∈ reach k c a 13 ↔ side c a = side c b) := by
  exact SplitHexagon.cut_partitions

/-- Every split has representatives on both sides. -/
theorem nonempty_sides :
    ∀ c : Color, ∃ i j : Taxon,
      side c (⟨8 + i.val, by omega⟩ : Node) = true ∧
      side c (⟨8 + j.val, by omega⟩ : Node) = false := by
  exact SplitHexagon.nonempty_sides

/-- The three nontrivial split colors are pairwise incompatible. -/
theorem four_color_intersections :
    ∀ c d : Fin 3, c ≠ d →
      (∃ a : Taxon, taxonSide c a = true ∧ taxonSide d a = true) ∧
      (∃ b : Taxon, taxonSide c b = true ∧ taxonSide d b = false) ∧
      (∃ e : Taxon, taxonSide c e = false ∧ taxonSide d e = true) ∧
      (∃ f : Taxon, taxonSide c f = false ∧ taxonSide d f = false) := by
  exact SplitHexagon.four_color_intersections

/-- The two rhombus fillings attach to different alternating boundary corners. -/
theorem separate_tilings :
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 1 2 v = true)) = {0,3,6} ∧
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 2 5 v = true)) = {1,7,4} := by
  exact SplitHexagon.separate_tilings

/-- Every bounded face of either completion has alternating two-color edges. -/
theorem exact_rhombi :
    ∀ k : Mode, k ≠ 0 → ∀ f : Quad, f ∈ faces k → rhombus k f := by
  exact SplitHexagon.exact_rhombi

/-- The three graphs have one, three, three bounded faces. -/
theorem core_face_counts :
    ∀ k : Mode, (edges k).length + 1 - activeCount k =
      if k.val == 0 then 1 else 3 := by
  exact SplitHexagon.core_face_counts

/-- No two disjoint edges cross properly in the explicit embedding. -/
theorem planar_proper_crossings_absent :
    ∀ k : Mode, ∀ e f : Edge, e ∈ edges k → f ∈ edges k →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ strictCross e.1 e.2.1 f.1 f.2.1 := by
  exact SplitHexagon.planar_proper_crossings_absent

/-- The bare cycle has fewer total edges than both quadrangulations. -/
theorem edge_minimal_witness :
    (edges 0).length < (edges 1).length ∧
    (edges 0).length < (edges 2).length := by
  exact SplitHexagon.edge_minimal_witness

/-- Five-taxon level-1 bare octagon has 13 total edges, completed quadrangulation 15. -/
theorem five_core_edge_counts :
    (fiveEdges false).length = 13 ∧ (fiveEdges true).length = 15 := by
  exact SplitHexagon.five_core_edge_counts

/-- The five-cycle frontier contains exactly 13 edges. -/
theorem five_frontier_count : fiveBoundary.length = 13 := by
  exact SplitHexagon.five_frontier_count

/-- Four incompatible colours twice, five trivial colours once. -/
theorem five_color_multiplicities :
    ∀ c : FiveColor, (fiveBoundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 4 then 2 else 1 := by
  exact SplitHexagon.five_color_multiplicities

/-- Each of the level-1 split edges changes exactly its own side. -/
theorem five_edge_color_sound :
    ∀ filled : Bool, ∀ e : FiveEdge, e ∈ fiveEdges filled →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 ∧
      (∀ c : FiveColor, c ≠ e.2.2 → fiveSide c e.1 = fiveSide c e.2.1) := by
  exact SplitHexagon.five_edge_color_sound

/-- Nine colour cuts realize the five-taxon level-1 split system. -/
theorem five_all_color_cuts :
    ∀ filled : Bool, ∀ c : FiveColor, ∀ a b : FiveNode,
      (b ∈ fiveReach filled c a 13 ↔ fiveSide c a = fiveSide c b) := by
  exact SplitHexagon.five_all_color_cuts

/-- Only the two listed one-bit diagonals can complete the eight-corner boundary. -/
theorem five_only_two_diagonals :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      fiveChordable p.1 p.2 = true)) = {(1,4),(4,7)} := by
  exact SplitHexagon.five_only_two_diagonals

/-- The added diagonals change only their named coordinate. -/
theorem five_inserted_chords_sound :
    ∀ e : FiveEdge, e ∈ fiveChords →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 := by
  exact SplitHexagon.five_inserted_chords_sound

/-- Every four-sided face in the completed five-cycle is a split rhombus. -/
theorem five_exact_rhombi : ∀ q : FiveQuad, q ∈ fiveFaces → fiveRhombus q := by
  exact SplitHexagon.five_exact_rhombi

/-- The five-cycle drawings have no proper edge crossings. -/
theorem five_no_proper_crossings :
    ∀ filled : Bool, ∀ e f : FiveEdge, e ∈ fiveEdges filled → f ∈ fiveEdges filled →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ fiveStrictCross e.1 e.2.1 f.1 f.2.1 := by
  exact SplitHexagon.five_no_proper_crossings

/-- One octagonal bounded face versus three rhombus faces. -/
theorem five_face_count :
    (fiveEdges false).length + 1 - 13 = 1 ∧
    (fiveEdges true).length + 1 - 13 = 3 := by
  exact SplitHexagon.five_face_count

/-- Frontier minimum with fewer total edges than the quadrangular minimum. -/
theorem five_strict_edge_separation :
    (fiveEdges false).length < (fiveEdges true).length := by
  exact SplitHexagon.five_strict_edge_separation

end SplitHexagonChallenge
