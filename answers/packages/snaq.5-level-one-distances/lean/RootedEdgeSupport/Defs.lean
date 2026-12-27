module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace RootedEdgeSupport

universe u v w

inductive MovePath {V : Type u} (adjacent : V → V → Prop) :
    V → V → ℕ → Prop
  | nil (x : V) : MovePath adjacent x x 0
  | cons {x y z : V} {n : ℕ} : adjacent x y → MovePath adjacent y z n →
      MovePath adjacent x z (n + 1)

noncomputable def editDistance {V : Type u} (adjacent : V → V → Prop)
    (x y : V) : ℕ :=
  sInf {n : ℕ | MovePath adjacent x y n}

/-- A legal marked move distance uses the connected semidirected extended CET graph.
The graph and the marker operation are inputs to this interface. -/
structure MoveGraph (S : Type v) where
  adjacent : S → S → Prop
  reversible : ∀ ⦃x y⦄, adjacent x y → adjacent y x
  connected : ∀ x y, ∃ n, MovePath adjacent x y n

structure MarkerModel (R : Type u) (S : Type v) (P : Type w) where
  graph : MoveGraph S
  unmarkedGraph : MoveGraph P
  project : R → P
  mark : R → S
  recover : S → Option R
  recovered : ∀ r, recover (mark r) = some r
  moveMarker : ∀ r s, r ≠ s → project r = project s → graph.adjacent (mark r) (mark s)

noncomputable def rootDistance {R : Type u} {S : Type v} {P : Type w}
    (M : MarkerModel R S P) (r s : R) : ℕ :=
  editDistance M.graph.adjacent (M.mark r) (M.mark s)

noncomputable def projectedDistance {R : Type u} {S : Type v} {P : Type w} [DecidableEq R]
    (M : MarkerModel R S P) (r s : R) : ℕ :=
  max (editDistance M.unmarkedGraph.adjacent (M.project r) (M.project s))
    (if r = s then 0 else 1)

def IsNatMetric {V : Type u} (distance : V → V → ℕ) : Prop :=
  (∀ x y, distance x y = 0 ↔ x = y) ∧
    (∀ x y, distance x y = distance y x) ∧
    (∀ x y z, distance x z ≤ distance x y + distance y z)

/-- An entry supplies distance from the crown or hybrid in its tree-edge component. -/
def awayFromEntry {V : Type u} (adjacent : V → V → Prop)
    (depth : V → ℕ) (x y : V) : Prop :=
  adjacent x y ∧ depth y = depth x + 1

inductive CrownTree
  | leaf : ℕ → CrownTree
  | fork : CrownTree → CrownTree → CrownTree

namespace CrownTree

inductive Same : CrownTree → CrownTree → Prop
  | leaf (a : ℕ) : Same (.leaf a) (.leaf a)
  | direct {a b c d : CrownTree} : Same a c → Same b d → Same (.fork a b) (.fork c d)
  | swapped {a b c d : CrownTree} : Same a d → Same b c → Same (.fork a b) (.fork c d)

def subtrees : CrownTree → List CrownTree
  | .leaf a => [.leaf a]
  | .fork a b => .fork a b :: subtrees a ++ subtrees b

def prependSpine (labels : List ℕ) (endTree : CrownTree) : CrownTree :=
  labels.foldr (fun n tree => .fork (.leaf n) tree) endTree

def terminalNNI (n : ℕ) (changed : Bool) : CrownTree :=
  let a := CrownTree.leaf (n - 2)
  let b := CrownTree.leaf (n - 1)
  let c := CrownTree.leaf n
  let endTree := if changed then CrownTree.fork b (.fork a c) else CrownTree.fork a (.fork b c)
  prependSpine ((List.range (n - 3)).map (· + 1)) endTree

open Classical in
noncomputable def occurrences (tree form : CrownTree) : ℕ :=
  (tree.subtrees.filter (fun t => decide (Same form t))).length

/- Eq. (1) as half the multiset difference, on the particular trees where no two
subtrees in one input are equivalent (each has a distinct leaf set). -/
open Classical in
noncomputable def nakhlehNoDuplicates (first second : CrownTree) : ℕ :=
  ((first.subtrees.filter (fun t => decide (second.occurrences t = 0))).length +
    (second.subtrees.filter (fun t => decide (first.occurrences t = 0))).length) / 2

end CrownTree

def cycleOrbit {A : Type u} [DecidableEq A] (blocks : List (Finset A)) :
    Finset (List (Finset A)) :=
  (Finset.range blocks.length).image (blocks.rotate ·) ∪
    (Finset.range blocks.length).image (blocks.reverse.rotate ·)

inductive EdgeKey (A : Type u)
  | bridge (split : Finset (Finset A))
  | cycle (order : Finset (List (Finset A))) (hybrid : Option (Finset A))
      (endpoints : Finset (Finset A))
  deriving DecidableEq

def cycleKey {A : Type u} [DecidableEq A] (order : List (Finset A))
    (hybrid : Option (Finset A)) (ends : Finset (Finset A)) : EdgeKey A :=
  .cycle (cycleOrbit order) hybrid ends

inductive Placement (V : Type u) (A : Type v)
  | bridge (split : Finset (Finset A))
  | cycle (blob : V) (endpoints : Finset (Finset A))

def placementKey {V : Type u} {A : Type v} [DecidableEq A]
    (ring : V → List (Finset A)) (hybrid : V → Option (Finset A)) :
    Placement V A → EdgeKey A
  | .bridge split => .bridge split
  | .cycle blob ends => cycleKey (ring blob) (hybrid blob) ends


def keys {E : Type u} {K : Type v} [DecidableEq K] (edges : Finset E)
    (key : E → K) : Finset K :=
  edges.image key

def goodMatching {E : Type u} {F : Type v} {K : Type w} [DecidableEq E] [DecidableEq F]
    (reference : Finset E) (sample : Finset F) (refKey : E → K) (sampleKey : F → K)
    (pairs : Finset (E × F)) : Prop :=
  pairs ⊆ reference.product sample ∧
    Set.InjOn Prod.fst (↑pairs : Set (E × F)) ∧
    Set.InjOn Prod.snd (↑pairs : Set (E × F)) ∧
    ∀ p ∈ pairs, refKey p.1 = sampleKey p.2

noncomputable def edgeSupport {B : Type u} {K : Type v} [DecidableEq K]
    (indices : Finset B) (weights : B → ℚ) (samples : B → Finset K) (key : K) : ℚ :=
  (∑ b ∈ indices, if key ∈ samples b then weights b else 0) /
    (∑ b ∈ indices, weights b)

end RootedEdgeSupport
