module

public import Mathlib

@[expose] public section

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
/-- The first three colors are the incompatible 3|3 splits. The others are the six trivial splits. -/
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
