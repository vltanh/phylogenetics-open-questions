module

public import SplitHexagon.Defs

@[expose] public section

namespace SplitHexagon

local instance (k : Mode) (q : Quad) : Decidable (rhombus k q) := by
  unfold rhombus
  infer_instance

local instance (q : FiveQuad) : Decidable (fiveRhombus q) := by
  unfold fiveRhombus
  infer_instance

local instance (a b c d : Node) : Decidable (strictCross a b c d) := by
  unfold strictCross
  infer_instance

local instance (a b c d : FiveNode) : Decidable (fiveStrictCross a b c d) := by
  unfold fiveStrictCross
  infer_instance

/-- Each taxon receives the prescribed corner's three split bits. -/
theorem outer_codes :
    ∀ t : Taxon, (outer t).val = outerNat t.val := by
  decide

/-- The hexagon has six core and six taxon edges. Either filling adds three. -/
theorem base_edge_count :
    (edges 0).length = 12 ∧ (edges 1).length = 15 ∧
      (edges 2).length = 15 := by
  decide

/-- Each construction has the same six core-boundary and six pendant edges. -/
theorem frontier_count : boundary.length = 12 := by
  decide

/-- The boundary has exactly the incompatible and trivial color multiplicities. -/
theorem frontier_color_multiplicities :
    ∀ c : Color, (boundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 3 then 2 else 1 := by
  decide

/-- The six bit-corner states induce a chordless hexagon in the cube graph. -/
theorem no_outer_chords :
    ∀ i j : Taxon, i ≠ j → adjacentCorners i j = false →
      ∀ k : Mode, ∀ c : Color,
        hasColoredEdge k c (outer i) (outer j) = false := by
  decide

/-- Only the missing complementary states 010 and 101 touch three corners. -/
theorem only_three_neighbor_centers :
    ∀ v : Fin 8, v.val ∉ cornerCodes →
      (neighborsOf v = 3 ↔ v.val = 2 ∨ v.val = 5) := by
  decide

/-- A complete classification of eligible center labels. -/
theorem only_two_center_choices :
    (Finset.univ.filter (fun v : Fin 8 =>
      v.val ∉ cornerCodes ∧ neighborsOf v = 3)) = {2,5} := by
  decide

/-- Every drawn edge changes exactly the split bit named by its color. -/
theorem color_separation :
    ∀ k : Mode, ∀ e : Edge, e ∈ edges k →
      side e.2.2 e.1 ≠ side e.2.2 e.2.1 ∧
      (∀ c : Color, c ≠ e.2.2 → side c e.1 = side c e.2.1) := by
  decide

/-- Deleting one color leaves precisely its two sides. -/
theorem cut_partitions :
    ∀ k : Mode, ∀ c : Color, ∀ a b : Node,
      active k a = true → active k b = true →
      (b ∈ reach k c a 13 ↔ side c a = side c b) := by
  decide

/-- Each of the nine color cuts separates two nonempty sets of taxa. -/
theorem nonempty_sides :
    ∀ c : Color, ∃ i j : Taxon,
      side c (⟨8 + i.val, Nat.add_lt_add_left i.isLt 8⟩ : Node) = true ∧
      side c (⟨8 + j.val, Nat.add_lt_add_left j.isLt 8⟩ : Node) = false := by
  decide

/-- Any two nontrivial colors have all four patterns on labelled taxa. -/
theorem four_color_intersections :
    ∀ c d : Fin 3, c ≠ d →
      (∃ a : Taxon, taxonSide c a = true ∧ taxonSide d a = true) ∧
      (∃ b : Taxon, taxonSide c b = true ∧ taxonSide d b = false) ∧
      (∃ e : Taxon, taxonSide c e = false ∧ taxonSide d e = true) ∧
      (∃ f : Taxon, taxonSide c f = false ∧ taxonSide d f = false) := by
  decide

/-- The center 010 meets a, c and e. Center 101 meets b, d and f. -/
theorem separate_tilings :
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 1 2 v = true)) = {0,3,6} ∧
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 2 5 v = true)) = {1,7,4} := by
  decide

/-- Each listed bounded cell is a quadrilateral of alternating colors. -/
theorem exact_rhombi :
    ∀ k : Mode, k ≠ 0 → ∀ f : Quad, f ∈ faces k → rhombus k f := by
  intro k _ f hf
  have checked : ∀ m : Mode, (faces m).all (fun q => decide (rhombus m q)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (checked k) f hf)

/-- Euler's formula for the three explicit connected planar graphs. -/
theorem core_face_counts :
    ∀ k : Mode, (edges k).length + 1 - activeCount k =
      if k.val == 0 then 1 else 3 := by
  decide

private def fullCrossingFree (e f : Edge) : Bool :=
  decide (e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
    ¬ strictCross e.1 e.2.1 f.1 f.2.1)

private theorem fullCrossingsChecked :
    ∀ k : Mode, (edges k).all (fun e => (edges k).all (fullCrossingFree e)) := by
  decide

/-- The integer-coordinate embedding has no proper crossing of disjoint edges. -/
theorem planar_proper_crossings_absent :
    ∀ k : Mode, ∀ e f : Edge, e ∈ edges k → f ∈ edges k →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ strictCross e.1 e.2.1 f.1 f.2.1 := by
  intro k e f he hf
  have row := List.all_eq_true.mp (fullCrossingsChecked k) e he
  exact of_decide_eq_true (List.all_eq_true.mp row f hf)

/-- The unfilled split graph uses strictly fewer total edges than either rhombus graph. -/
theorem edge_minimal_witness :
    (edges 0).length < (edges 1).length ∧
    (edges 0).length < (edges 2).length := by
  decide


/-- The actual five-taxon cycle has a split-faithful octagon of length eight. -/
theorem five_core_edge_counts :
    (fiveEdges false).length = 13 ∧ (fiveEdges true).length = 15 := by
  decide

/-- Frontier is fixed: eight cycle edges plus five taxon pendants. -/
theorem five_frontier_count : fiveBoundary.length = 13 := by
  decide

/-- All four incompatible colours occur twice and all five trivial colours once. -/
theorem five_color_multiplicities :
    ∀ c : FiveColor, (fiveBoundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 4 then 2 else 1 := by
  decide

/-- Every edge changes precisely its own split bit. -/
theorem five_edge_color_sound :
    ∀ filled : Bool, ∀ e : FiveEdge, e ∈ fiveEdges filled →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 ∧
      (∀ c : FiveColor, c ≠ e.2.2 → fiveSide c e.1 = fiveSide c e.2.1) := by
  decide

/-- Deleting one split colour gives precisely two connected split sides. -/
theorem five_all_color_cuts :
    ∀ filled : Bool, ∀ c : FiveColor, ∀ a b : FiveNode,
      (b ∈ fiveReach filled c a 13 ↔ fiveSide c a = fiveSide c b) := by
  decide

/-- Exactly two nonboundary one-bit chords exist between the eight corners. -/
theorem five_only_two_diagonals :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      fiveChordable p.1 p.2 = true)) = {(1,4),(4,7)} := by
  decide

/-- Both inserted chords change the named split. -/
theorem five_inserted_chords_sound :
    ∀ e : FiveEdge, e ∈ fiveChords →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 := by
  decide

/-- The three supplied bounded faces have correct alternating split colours. -/
theorem five_exact_rhombi : ∀ q : FiveQuad, q ∈ fiveFaces → fiveRhombus q := by
  intro q hq
  have checked : fiveFaces.all (fun face => decide (fiveRhombus face)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked q hq)

private def fiveCrossingFree (e f : FiveEdge) : Bool :=
  decide (e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
    ¬ fiveStrictCross e.1 e.2.1 f.1 f.2.1)

private theorem fiveCrossingsChecked :
    ∀ filled : Bool, (fiveEdges filled).all (fun e => (fiveEdges filled).all (fiveCrossingFree e)) := by
  decide

/-- No proper crossings of disjoint edges in the straight-line embedding. -/
theorem five_no_proper_crossings :
    ∀ filled : Bool, ∀ e f : FiveEdge, e ∈ fiveEdges filled → f ∈ fiveEdges filled →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ fiveStrictCross e.1 e.2.1 f.1 f.2.1 := by
  intro filled e f he hf
  have row := List.all_eq_true.mp (fiveCrossingsChecked filled) e he
  exact of_decide_eq_true (List.all_eq_true.mp row f hf)

/-- Fixed 13-vertex disk: one bounded face versus three. -/
theorem five_face_count :
    (fiveEdges false).length + 1 - 13 = 1 ∧
    (fiveEdges true).length + 1 - 13 = 3 := by
  decide

/-- The non-quadrangular realization uses strictly fewer total edges. -/
theorem five_strict_edge_separation :
    (fiveEdges false).length < (fiveEdges true).length := by
  decide

end SplitHexagon
