import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace SplitHexagon

abbrev Taxon := Fin 6
abbrev Node := Fin 14
abbrev Color := Fin 9
abbrev Mode := Fin 3
abbrev Edge := Node × Node × Color
abbrev Quad := Fin 4 → Node

/-- Six corners, in taxon order, encoded in the three nontrivial split bits. -/
def outer : Taxon → Node := ![0, 1, 3, 7, 6, 4]
def cornerCodes : List Nat := [0, 1, 3, 7, 6, 4]

def corePresent (k : Mode) (v : Nat) : Bool :=
  cornerCodes.contains v || (k.val == 1 && v == 2) || (k.val == 2 && v == 5)
def active (k : Mode) (v : Node) : Bool :=
  corePresent k v.val || decide (8 ≤ v.val)

def outerNat : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 6 | 5 => 4 | _ => 0

def coreCode (v : Node) : Nat :=
  if v.val < 8 then v.val else outerNat (v.val - 8)

def splitBit (bit state : Nat) : Bool := ((state / 2^bit) % 2) == 1
/-- The first three colors are the incompatible 3|3 splits; the others are the six trivial splits. -/
def side (c : Color) (v : Node) : Bool :=
  if c.val < 3 then splitBit c.val (coreCode v)
  else v.val == c.val + 5

/-- Hexagonal boundary, followed by one pendant edge for every taxon. -/
def boundary : List Edge :=
  [(0,1,0),(1,3,1),(3,7,2),(7,6,0),(6,4,1),(4,0,2),
   (8,0,3),(9,1,4),(10,3,5),(11,7,6),(12,6,7),(13,4,8)]

def spokes0 : List Edge := [(2,0,1),(2,3,0),(2,6,2)]
def spokes1 : List Edge := [(5,1,2),(5,7,1),(5,4,0)]

def edges (mode : Mode) : List Edge :=
  boundary ++ (if mode.val == 1 then spokes0 else if mode.val == 2 then spokes1 else [])

def hasColoredEdge (k : Mode) (c : Color) (u v : Node) : Bool :=
  (edges k).any (fun e => e.2.2 == c &&
    ((e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)))

def edgeExcluding (k : Mode) (forbid : Color) (u v : Node) : Bool :=
  (edges k).any (fun e => e.2.2 != forbid &&
    ((e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)))

/-- Extend the set of seen vertices along each edge of an allowed color.
The input mask stays fixed during one round. -/
def extendBits {n colors : Nat} (edges : List (Fin n × Fin n × Fin colors))
    (forbid : Fin colors) (seen : Nat) : Nat :=
  edges.foldl (fun next (u, v, color) =>
    if color == forbid then next
    else
      let next := if seen.testBit u.val then next ||| (1 <<< v.val) else next
      if seen.testBit v.val then next ||| (1 <<< u.val) else next) seen

/-- Iterate the breadth-first expansion for at most the specified number of rounds. -/
def reachBits {n colors : Nat} (edges : List (Fin n × Fin n × Fin colors))
    (forbid : Fin colors) : Nat → Nat → Nat
  | 0, seen => seen
  | rounds + 1, seen =>
    let next := extendBits edges forbid seen
    if next == seen then seen else reachBits edges forbid rounds next

def reach (k : Mode) (c : Color) (seed : Node) (rounds : Nat) : Finset Node :=
  let seen := reachBits (edges k) c rounds (1 <<< seed.val)
  Finset.univ.filter (fun v => seen.testBit v.val)

def oneBit (a b : Nat) : Bool :=
  let diff := Nat.xor a b
  diff == 1 || diff == 2 || diff == 4

def neighborsOf (v : Fin 8) : Nat :=
  (cornerCodes.filter (fun x => oneBit x v.val)).length

def adjacentCorners (i j : Taxon) : Bool :=
  ((i.val+1)%6 == j.val) || ((j.val+1)%6 == i.val)

def faces (k : Mode) : List Quad :=
  if k.val == 1 then
    [![0,1,3,2],![3,7,6,2],![6,4,0,2]]
  else if k.val == 2 then
    [![1,3,7,5],![7,6,4,5],![4,0,1,5]]
  else []

def rhombus (k : Mode) (q : Quad) : Prop :=
  ∃ c d : Color, c ≠ d ∧ c.val < 3 ∧ d.val < 3 ∧
    hasColoredEdge k c (q 0) (q 1) = true ∧
    hasColoredEdge k d (q 1) (q 2) = true ∧
    hasColoredEdge k c (q 2) (q 3) = true ∧
    hasColoredEdge k d (q 3) (q 0) = true

/-- Exact integer coordinates: both choices of center have the same planar projection. -/
def coord (v : Node) : ℤ × ℤ :=
  match v.val with
  | 0 => (0,0) | 1 => (2,0) | 3 => (3,2) | 7 => (2,4)
  | 6 => (0,4) | 4 => (-1,2) | 2 => (1,2) | 5 => (1,2)
  | 8 => (-2,-4) | 9 => (4,-4) | 10 => (7,2)
  | 11 => (4,8) | 12 => (-2,8) | 13 => (-5,2)
  | _ => (0,0)

def orient (a b c : Node) : ℤ :=
  ((coord b).1 - (coord a).1)*((coord c).2 - (coord a).2) -
  ((coord b).2 - (coord a).2)*((coord c).1 - (coord a).1)

def strictCross (u v x y : Node) : Prop :=
  orient u v x * orient u v y < 0 ∧ orient x y u * orient x y v < 0

/-- Adjacency of two vertices, ignoring colors. -/
def adjacent (k : Mode) (u v : Node) : Bool :=
  (edges k).any (fun e => (e.1 == u && e.2.1 == v) ||
    (e.1 == v && e.2.1 == u))

def taxonSide (c : Fin 3) (t : Taxon) : Bool := splitBit c.val (outerNat t.val)

def activeCount (k : Mode) : Nat := if k.val == 0 then 12 else 13


/- The five-taxon level-1 5-dart from NANUQ Lemma 32. -/
abbrev FiveNode := Fin 13
abbrev FiveColor := Fin 9
abbrev FiveEdge := FiveNode × FiveNode × FiveColor
abbrev FiveQuad := Fin 4 → FiveNode

def fiveCode (v : FiveNode) : Nat :=
  match v.val with
  | 0 => 12 | 1 => 13 | 2 => 15 | 3 => 7 | 4 => 5 | 5 => 1
  | 6 => 0 | 7 => 4 | 8 => 12 | 9 => 15 | 10 => 7 | 11 => 1 | _ => 0

def fiveSide (c : FiveColor) (v : FiveNode) : Bool :=
  if c.val < 4 then splitBit (3-c.val) (fiveCode v)
  else v.val == c.val+4

def fiveBoundary : List FiveEdge :=
  [(0,1,3),(1,2,2),(2,3,0),(3,4,2),(4,5,1),(5,6,3),(6,7,1),(7,0,0),
   (8,0,4),(9,2,5),(10,3,6),(11,5,7),(12,6,8)]

def fiveChords : List FiveEdge := [(1,4,0),(4,7,3)]

def fiveEdges (filled : Bool) : List FiveEdge :=
  fiveBoundary ++ (if filled then fiveChords else [])

def fiveColoredEdge (filled : Bool) (c : FiveColor) (u v : FiveNode) : Bool :=
  (fiveEdges filled).any (fun e => e.2.2 == c &&
    ((e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)))

def fiveReach (filled : Bool) (c : FiveColor) (a : FiveNode) (rounds : Nat) : Finset FiveNode :=
  let seen := reachBits (fiveEdges filled) c rounds (1 <<< a.val)
  Finset.univ.filter (fun v => seen.testBit v.val)

def fiveCorners : Fin 8 → Nat := ![12,13,15,7,5,1,0,4]

def fiveChordable (i j : Fin 8) : Bool :=
  decide (i < j) && j.val != i.val+1 && !(i.val==0 && j.val==7) &&
  ((Nat.xor (fiveCorners i) (fiveCorners j)) == 1 ||
   (Nat.xor (fiveCorners i) (fiveCorners j)) == 2 ||
   (Nat.xor (fiveCorners i) (fiveCorners j)) == 4 ||
   (Nat.xor (fiveCorners i) (fiveCorners j)) == 8)

def fiveFaces : List FiveQuad :=
  [![1,2,3,4],![4,5,6,7],![0,1,4,7]]

def fiveRhombus (q : FiveQuad) : Prop :=
  ∃ c d : FiveColor, c ≠ d ∧ c.val < 4 ∧ d.val < 4 ∧
    fiveColoredEdge true c (q 0) (q 1) = true ∧
    fiveColoredEdge true d (q 1) (q 2) = true ∧
    fiveColoredEdge true c (q 2) (q 3) = true ∧
    fiveColoredEdge true d (q 3) (q 0) = true

def fiveCoord (v : FiveNode) : ℤ × ℤ :=
  match v.val with
  | 0 => (0,0) | 1 => (-1,1) | 2 => (-1,3) | 3 => (-3,3)
  | 4 => (-3,1) | 5 => (-4,-1) | 6 => (-3,-2) | 7 => (-2,0)
  | 8 => (2,-2) | 9 => (0,5) | 10 => (-5,5) | 11 => (-6,-2)
  | _ => (-3,-4)

def fiveOrient (a b c : FiveNode) : ℤ :=
  ((fiveCoord b).1-(fiveCoord a).1)*((fiveCoord c).2-(fiveCoord a).2) -
  ((fiveCoord b).2-(fiveCoord a).2)*((fiveCoord c).1-(fiveCoord a).1)

def fiveStrictCross (a b c d : FiveNode) : Prop :=
  fiveOrient a b c * fiveOrient a b d < 0 ∧
  fiveOrient c d a * fiveOrient c d b < 0

end SplitHexagon
-- END SHARED DEFINITIONS

namespace SplitHexagonChallenge
open SplitHexagon

/-- Six corner bitstrings in taxon order. -/
theorem outer_codes :
    ∀ t : Taxon, (outer t).val = outerNat t.val := by
  sorry

/-- All three realizations have exactly twelve or fifteen edges. -/
theorem base_edge_count :
    (edges 0).length = 12 ∧ (edges 1).length = 15 ∧
      (edges 2).length = 15 := by
  sorry

/-- Each realization has the sharp split-system frontier count. -/
theorem frontier_count : boundary.length = 12 := by
  sorry

/-- Two boundary edges for each incompatible color, one for each trivial color. -/
theorem frontier_color_multiplicities :
    ∀ c : Color, (boundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 3 then 2 else 1 := by
  sorry

/-- Distinct nonconsecutive boundary corners cannot be joined by a split edge. -/
theorem no_outer_chords :
    ∀ i j : Taxon, i ≠ j → adjacentCorners i j = false →
      ∀ k : Mode, ∀ c : Color,
        hasColoredEdge k c (outer i) (outer j) = false := by
  sorry

/-- The two omitted cube states alone have three boundary neighbors. -/
theorem only_three_neighbor_centers :
    ∀ v : Fin 8, v.val ∉ cornerCodes →
      (neighborsOf v = 3 ↔ v.val = 2 ∨ v.val = 5) := by
  sorry

/-- There are exactly two three-spoke completions. -/
theorem only_two_center_choices :
    (Finset.univ.filter (fun v : Fin 8 =>
      v.val ∉ cornerCodes ∧ neighborsOf v = 3)) = {2,5} := by
  sorry

/-- An edge changes its own split bit and no other split bit. -/
theorem color_separation :
    ∀ k : Mode, ∀ e : Edge, e ∈ edges k →
      side e.2.2 e.1 ≠ side e.2.2 e.2.1 ∧
      (∀ c : Color, c ≠ e.2.2 → side c e.1 = side c e.2.1) := by
  sorry

/-- Deleting a color gives precisely the prescribed two split components. -/
theorem cut_partitions :
    ∀ k : Mode, ∀ c : Color, ∀ a b : Node,
      active k a = true → active k b = true →
      (b ∈ reach k c a 13 ↔ side c a = side c b) := by
  sorry

/-- Every split has representatives on both sides. -/
theorem nonempty_sides :
    ∀ c : Color, ∃ i j : Taxon,
      side c (⟨8 + i.val, by omega⟩ : Node) = true ∧
      side c (⟨8 + j.val, by omega⟩ : Node) = false := by
  sorry

/-- The three nontrivial split colors are pairwise incompatible. -/
theorem four_color_intersections :
    ∀ c d : Fin 3, c ≠ d →
      (∃ a : Taxon, taxonSide c a = true ∧ taxonSide d a = true) ∧
      (∃ b : Taxon, taxonSide c b = true ∧ taxonSide d b = false) ∧
      (∃ e : Taxon, taxonSide c e = false ∧ taxonSide d e = true) ∧
      (∃ f : Taxon, taxonSide c f = false ∧ taxonSide d f = false) := by
  sorry

/-- The two rhombus fillings attach to different alternating boundary corners. -/
theorem separate_tilings :
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 1 2 v = true)) = {0,3,6} ∧
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 2 5 v = true)) = {1,7,4} := by
  sorry

/-- Every bounded face of either completion has alternating two-color edges. -/
theorem exact_rhombi :
    ∀ k : Mode, k ≠ 0 → ∀ f : Quad, f ∈ faces k → rhombus k f := by
  sorry

/-- The three graphs have one, three, three bounded faces. -/
theorem core_face_counts :
    ∀ k : Mode, (edges k).length + 1 - activeCount k =
      if k.val == 0 then 1 else 3 := by
  sorry

/-- No two disjoint edges cross properly in the explicit embedding. -/
theorem planar_proper_crossings_absent :
    ∀ k : Mode, ∀ e f : Edge, e ∈ edges k → f ∈ edges k →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ strictCross e.1 e.2.1 f.1 f.2.1 := by
  sorry

/-- The bare cycle has fewer total edges than both quadrangulations. -/
theorem edge_minimal_witness :
    (edges 0).length < (edges 1).length ∧
    (edges 0).length < (edges 2).length := by
  sorry

/-- Five-taxon level-1 bare octagon has 13 total edges, completed quadrangulation 15. -/
theorem five_core_edge_counts :
    (fiveEdges false).length = 13 ∧ (fiveEdges true).length = 15 := by
  sorry

/-- The five-cycle frontier contains exactly 13 edges. -/
theorem five_frontier_count : fiveBoundary.length = 13 := by
  sorry

/-- Four incompatible colours twice, five trivial colours once. -/
theorem five_color_multiplicities :
    ∀ c : FiveColor, (fiveBoundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 4 then 2 else 1 := by
  sorry

/-- Each of the level-1 split edges changes exactly its own side. -/
theorem five_edge_color_sound :
    ∀ filled : Bool, ∀ e : FiveEdge, e ∈ fiveEdges filled →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 ∧
      (∀ c : FiveColor, c ≠ e.2.2 → fiveSide c e.1 = fiveSide c e.2.1) := by
  sorry

/-- Nine colour cuts realize the five-taxon level-1 split system. -/
theorem five_all_color_cuts :
    ∀ filled : Bool, ∀ c : FiveColor, ∀ a b : FiveNode,
      (b ∈ fiveReach filled c a 13 ↔ fiveSide c a = fiveSide c b) := by
  sorry

/-- Only the two listed one-bit diagonals can complete the eight-corner boundary. -/
theorem five_only_two_diagonals :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      fiveChordable p.1 p.2 = true)) = {(1,4),(4,7)} := by
  sorry

/-- The added diagonals change only their named coordinate. -/
theorem five_inserted_chords_sound :
    ∀ e : FiveEdge, e ∈ fiveChords →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 := by
  sorry

/-- Every four-sided face in the completed five-cycle is a split rhombus. -/
theorem five_exact_rhombi : ∀ q : FiveQuad, q ∈ fiveFaces → fiveRhombus q := by
  sorry

/-- The five-cycle drawings have no proper edge crossings. -/
theorem five_no_proper_crossings :
    ∀ filled : Bool, ∀ e f : FiveEdge, e ∈ fiveEdges filled → f ∈ fiveEdges filled →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ fiveStrictCross e.1 e.2.1 f.1 f.2.1 := by
  sorry

/-- One octagonal bounded face versus three rhombus faces. -/
theorem five_face_count :
    (fiveEdges false).length + 1 - 13 = 1 ∧
    (fiveEdges true).length + 1 - 13 = 3 := by
  sorry

/-- Frontier minimum with fewer total edges than the quadrangular minimum. -/
theorem five_strict_edge_separation :
    (fiveEdges false).length < (fiveEdges true).length := by
  sorry

end SplitHexagonChallenge
