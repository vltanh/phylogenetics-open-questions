import Mathlib

namespace CrossingCounts

/-- Ordered binary trees retain distinct gene occurrences even when labels coincide. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

namespace Tree

variable {α : Type*}

def labels : Tree α → List α
  | .leaf a => [a]
  | .fork l r => l.labels ++ r.labels

def contains [DecidableEq α] (t : Tree α) (a : α) : Bool := decide (a ∈ t.labels)

def tally (b : Bool) : ℕ := if b then 1 else 0

def leaves (t : Tree α) : ℕ := t.labels.length

def hits (p : α → Bool) (t : Tree α) : ℕ := (t.labels.filter p).length

def someMarked (p : α → Bool) : Tree α → Bool
  | .leaf a => p a
  | .fork l r => l.someMarked p || r.someMarked p

def allMarked (p : α → Bool) : Tree α → Bool
  | .leaf a => p a
  | .fork l r => l.allMarked p && r.allMarked p

/-- Maximal subtrees all of whose occurrences are marked. -/
def frontier (p : α → Bool) : Tree α → ℕ
  | .leaf a => tally (p a)
  | .fork l r =>
    if l.allMarked p && r.allMarked p then 1 else l.frontier p + r.frontier p

/-- Sum of a local predicate over internal gene vertices. -/
def countForks (f : Tree α → Tree α → Bool) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => l.countForks f + r.countForks f + tally (f l r)

def retainedForks (p : α → Bool) (t : Tree α) : ℕ :=
  t.countForks fun l r => l.someMarked p && r.someMarked p

def fullForks (p : α → Bool) (t : Tree α) : ℕ :=
  t.countForks fun l r => l.allMarked p && r.allMarked p

def externalForks (p : α → Bool) (t : Tree α) : ℕ :=
  t.countForks fun l r => l.someMarked p && r.someMarked p &&
    !(l.allMarked p && r.allMarked p)

/-- Gene edges crossing into the clade from a parent outside it. -/
def enteringEdges (p : α → Bool) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => l.enteringEdges p + r.enteringEdges p +
      (if l.allMarked p && r.allMarked p then 0 else
        tally (l.allMarked p) + tally (r.allMarked p))

def leafSum (f : α → ℕ) : Tree α → ℕ
  | .leaf a => f a
  | .fork l r => l.leafSum f + r.leafSum f

def internalSum (f : Tree α → ℕ) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => l.internalSum f + r.internalSum f + f (.fork l r)

def nodeSum (f : Tree α → ℕ) : Tree α → ℕ
  | .leaf a => f (.leaf a)
  | .fork l r => l.nodeSum f + r.nodeSum f + f (.fork l r)

def isUnary (p : α → Bool) : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => tally (l.someMarked p != r.someMarked p)

/-- The gene vertex maps to this species clade when all of its labels lie in the
clade and, at an internal species vertex, neither daughter clade contains them all.
At that image a duplication has at least one gene child mapping to the same vertex. -/
def dupHere [DecidableEq α] (s g : Tree α) : ℕ :=
  g.countForks fun l r =>
    (l.allMarked s.contains && r.allMarked s.contains) &&
      match s with
      | .leaf _ => true
      | .fork sl sr =>
        !(l.allMarked sl.contains && r.allMarked sl.contains) &&
        !(l.allMarked sr.contains && r.allMarked sr.contains) &&
        (!(l.allMarked sl.contains || l.allMarked sr.contains) ||
         !(r.allMarked sl.contains || r.allMarked sr.contains))

def duplicationCount [DecidableEq α] (s g : Tree α) : ℕ := s.nodeSum fun c => c.dupHere g

/-- At an internal clade, an external retained fork and a duplication mapped to
the clade are the two contributions identified in the manuscript. -/
def crossingCount [DecidableEq α] (s g : Tree α) : ℕ :=
  s.internalSum fun c => g.externalForks c.contains + c.dupHere g

def labelPresent [DecidableEq α] (g : Tree α) (a : α) : Bool :=
  g.someMarked fun b => decide (b = a)

def represented [DecidableEq α] (s g : Tree α) : ℕ :=
  s.leafSum fun a => tally (g.labelPresent a)

def omitted [DecidableEq α] (s g : Tree α) : ℕ :=
  s.internalSum (isUnary g.labelPresent)

/-- The origin contributes no crossings of an entering species edge. For every
proper clade, count the gene edges whose image paths cross the edge into it. -/
def pathTotal [DecidableEq α] (s g : Tree α) : ℕ :=
  s.nodeSum (fun c => g.enteringEdges c.contains) - g.enteringEdges s.contains

/-- Gene images are calculated within the occupied species LCA. Every speciation
removes two losses from the sum of the crossed species-edge counts. -/
def lossCount [DecidableEq α] (s g : Tree α) : ℤ :=
  (s.pathTotal g : ℤ) - 2 * ((g.leaves : ℤ) - 1 - s.duplicationCount g)

def allClades (p : Tree α → Prop) : Tree α → Prop
  | .leaf a => p (.leaf a)
  | .fork l r => p (.fork l r) ∧ l.allClades p ∧ r.allClades p

/-- The species subtree is rooted at the LCA of the observed gene labels. -/
def IsOrigin [DecidableEq α] (s g : Tree α) : Prop :=
  g.allMarked s.contains = true ∧
    match s with
    | .leaf _ => True
    | .fork l r =>
      l.allClades (fun c => g.allMarked c.contains = false) ∧
      r.allClades (fun c => g.allMarked c.contains = false)

/-- Keep branching at mixed clades. At a terminal vertex, record whether
both gene child subtrees contain its species label. -/
def annotation (mixed : Tree α → Bool) : Tree α → Tree Bool
  | .leaf a => .leaf (mixed (.leaf a))
  | .fork l r =>
    if mixed (.fork l r) then .fork (l.annotation mixed) (r.annotation mixed) else .leaf false

def annotationFrontiers (cuts : List (Tree Bool)) (mixed : Bool) : ℕ :=
  (cuts.map fun cut => cut.hits (· == mixed)).sum

def annotationForks (cuts : List (Tree Bool)) : ℕ :=
  (cuts.map fun cut => cut.countForks (fun _ _ => true)).sum

end Tree
end CrossingCounts
