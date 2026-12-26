import NNINeighborhoods.Defs
namespace NNINeighborhoods

abbrev CoreTree := List ℕ

def maskSubset (a b : ℕ) : Bool := (a &&& b) == a

def singletonMask (a : ℕ) : Bool := a != 0 && (a &&& (a - 1)) == 0

def sortTree (t : CoreTree) : CoreTree := t.insertionSort (· ≤ ·)

def insertCoreLeaf (n p : ℕ) (t : CoreTree) : CoreTree :=
  let bit := 2 ^ n
  let all := 2 ^ n - 2
  if p == all then sortTree (p :: t)
  else
    let q := if singletonMask p then p + bit else p
    sortTree (q :: t.map (fun s => if maskSubset p s then s + bit else s))

def corePorts (n : ℕ) (t : CoreTree) : List ℕ :=
  [2 ^ n - 2] ++ ((List.range n).drop 1).map (fun i => 2 ^ i) ++ t

/-- Successively insert the new largest-labelled leaf into each edge.
Deletion and suppression of that leaf is the inverse construction. -/
def insertionTrees : ℕ → List CoreTree
  | 0 => [[]]
  | 1 => [[]]
  | 2 => [[]]
  | 3 => [[]]
  | n + 4 => (insertionTrees (n + 3)).flatMap (fun t =>
      (corePorts (n + 3) t).map (fun p => insertCoreLeaf (n + 3) p t))

/-- The two literal rooted NNI replacements of every nontrivial clade.
Rooting at labelled leaf 0 encodes an unrooted tree without adding a free root. -/
def coreNeighbors (n : ℕ) (t : CoreTree) : List CoreTree :=
  t.flatMap (fun c =>
    let p := (t.filter (fun q => q != c && maskSubset c q)).foldl min (2 ^ n - 2)
    let bit := (((List.range n).map (fun i => 2 ^ i)).filter (fun b => maskSubset b c)).foldl min (2 ^ n)
    let a := (t.filter (fun q => q != c && maskSubset q c && maskSubset bit q)).foldl max bit
    let b := c - a
    let d := p - c
    [sortTree ((a + d) :: t.erase c), sortTree ((b + d) :: t.erase c)])

/-- Undirected internal skeleton, in the split/clade representation. -/
def coreParent (n c : ℕ) (t : CoreTree) : ℕ :=
  (t.filter (fun q => q != c && maskSubset c q)).foldl min (2 ^ n - 2)

def coreAdjacency (n c : ℕ) (t : CoreTree) : List ℕ :=
  (if c == 2 ^ n - 2 then [] else [coreParent n c t]) ++
    t.filter (fun q => q != c && coreParent n q t == c)

def coreShape (n : ℕ) (t : CoreTree) : ℕ :=
  if n ≤ 5 then n - 3
  else
    let vertices := (2 ^ n - 2) :: t
    let centers := vertices.filter (fun c => (coreAdjacency n c t).length == 3)
    if n == 6 then (if centers.isEmpty then 3 else 4)
    else if n == 7 then (if centers.isEmpty then 5 else 6)
    else if centers.isEmpty then 7
    else if centers.length == 2 then 10
    else
      let c := centers.headD 0
      let leaves := (coreAdjacency n c t).filter (fun v => (coreAdjacency n v t).length == 1)
      if leaves.length == 2 then 8 else 9

structure FiniteGraphData where
  rows : Array (List ℕ)
  source : ℕ
  labels : Array ℕ

def graphRow (g : FiniteGraphData) (i : Fin g.rows.size) : Finset ℕ :=
  (g.rows.getD i.val []).toFinset

def graphLevel (g : FiniteGraphData) (i : Fin g.rows.size) : ℕ :=
  g.labels.getD i.val 0

def graphStep (g : FiniteGraphData) (i j : Fin g.rows.size) : Prop :=
  j.val ∈ graphRow g i

/-- Linear-size certificate conditions: each row is checked once, and no
all-pairs shortest-path claim is trusted or assumed. -/
def RowConditions (g : FiniteGraphData) : Prop :=
  g.source < g.rows.size ∧ g.labels.size = g.rows.size ∧
  g.labels.getD g.source 0 = 0 ∧
  ∀ i : Fin g.rows.size,
    (graphLevel g i = 0 → i.val = g.source) ∧
    (∀ j ∈ graphRow g i, j < g.rows.size ∧ graphLevel g i ≤ g.labels.getD j 0 + 1) ∧
    (graphLevel g i ≠ 0 → ∃ j ∈ graphRow g i,
      g.labels.getD j 0 + 1 = graphLevel g i)

/-- A checked adjacency row is exactly the set of the concrete NNI neighbors
of the corresponding binary tree. -/
def RowsExact (n : ℕ) (trees : Array CoreTree) (g : FiniteGraphData) : Prop :=
  trees.size = g.rows.size ∧
  ∀ i : Fin g.rows.size,
    (graphRow g i).image (fun j => trees.getD j []) =
      (coreNeighbors n (trees.getD i.val [])).toFinset

def fullChangeHistogram (trees : Array CoreTree) (g : FiniteGraphData) (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin g.rows.size =>
    Disjoint (trees.getD i.val []).toFinset (trees.getD g.source []).toFinset ∧
      graphLevel g i = s)).card

def fullChangeSix (trees : Array CoreTree) (g : FiniteGraphData) : List ℕ :=
  (List.range 6).map (fullChangeHistogram trees g)

def shapeMultiplicity (n shape : ℕ) (trees : Array CoreTree) : ℕ :=
  (trees.toList.filter (fun t => coreShape n t == shape)).length

end NNINeighborhoods
