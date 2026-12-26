module

public import Mathlib

@[expose] public section

namespace NodalDiameter

/-- The two children are stored in an order. Rooted tree isomorphism
below forgets that order. The empty tree is excluded. -/
inductive Tree (α : Type) where
  | leaf (label : α)
  | fork (left right : Tree α)

def Tree.labels {α : Type} : Tree α → List α
  | .leaf a => [a]
  | .fork left right => left.labels ++ right.labels

def Tree.Valid {n : ℕ} (T : Tree (Fin n)) : Prop :=
  T.labels.Nodup ∧ ∀ i : Fin n, i ∈ T.labels

inductive SameTree {α : Type} : Tree α → Tree α → Prop where
  | leaf (a : α) : SameTree (.leaf a) (.leaf a)
  | fork {A B C D : Tree α} :
      SameTree A C → SameTree B D → SameTree (.fork A B) (.fork C D)
  | swap {A B C D : Tree α} :
      SameTree A D → SameTree B C → SameTree (.fork A B) (.fork C D)

def Tree.leafCount {α : Type} : Tree α → ℕ
  | .leaf _ => 1
  | .fork left right => left.leafCount + right.leafCount

/-- Number of edges from the root to a label that is present. -/
def Tree.rootDist {α : Type} [DecidableEq α] : Tree α → α → ℕ
  | .leaf _, _ => 0
  | .fork left right, i =>
      if i ∈ left.labels then left.rootDist i + 1 else right.rootDist i + 1

/-- The distance from the common ancestor of i and j to i.
The search descends while the two labels are on the same side. -/
def Tree.split {α : Type} [DecidableEq α] : Tree α → α → α → ℕ
  | .leaf _, _, _ => 0
  | .fork left right, i, j =>
      if i ∈ left.labels then
        if j ∈ left.labels then left.split i j else left.rootDist i + 1
      else
        if j ∈ left.labels then right.rootDist i + 1 else right.split i j

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => ij.1 ≠ ij.2)

def nodal {n : ℕ} (T U : Tree (Fin n)) : ℕ :=
  (orderedPairs n).sum fun ij =>
    let a := T.split ij.1 ij.2
    let b := U.split ij.1 ij.2
    (a - b) + (b - a)

def splitSum {n : ℕ} (T : Tree (Fin n)) : ℕ :=
  (orderedPairs n).sum fun ij => T.split ij.1 ij.2

def overlap {n : ℕ} (T U : Tree (Fin n)) : ℕ :=
  (orderedPairs n).sum fun ij =>
    min (T.split ij.1 ij.2 - 1) (U.split ij.1 ij.2 - 1)

def Tree.rootProduct {α : Type} : Tree α → ℕ
  | .leaf _ => 0
  | .fork left right => left.leafCount * right.leafCount

/-- The size of the subtree rooted at each vertex, with multiplicity. -/
def Tree.subtreeSizes {α : Type} : Tree α → List ℕ
  | .leaf _ => [1]
  | .fork left right =>
      (left.leafCount + right.leafCount) :: (left.subtreeSizes ++ right.subtreeSizes)

/-- One split-side size per edge after suppressing the root. For the new
edge, record the size of the left side. -/
def Tree.suppressedSizes {α : Type} : Tree α → List ℕ
  | .leaf _ => []
  | .fork left right => left.subtreeSizes ++ right.subtreeSizes.drop 1

def terminalWiener {n : ℕ} (T : Tree (Fin n)) : ℕ :=
  (T.suppressedSizes.map (fun s => s * (n - s))).sum

def wienerLimit (n : ℕ) : ℕ :=
  n * (n - 1) + (Finset.Icc 2 (n - 2)).sum (fun s => s * (n - s))

def rootExcess {n : ℕ} (T : Tree (Fin n)) : ℕ := T.rootProduct - (n - 1)

def diameterValue (n : ℕ) : ℕ := (n ^ 3 + 6 - 7 * n) / 3

def caterpillar {α : Type} : List α → Option (Tree α)
  | [] => none
  | x :: xs =>
      match caterpillar xs with
      | none => some (.leaf x)
      | some tail => some (.fork (.leaf x) tail)

def IsOrder {n : ℕ} (xs : List (Fin n)) : Prop :=
  xs.Nodup ∧ ∀ i : Fin n, i ∈ xs

def HasOrder {n : ℕ} (T : Tree (Fin n)) (xs : List (Fin n)) : Prop :=
  ∃ C, caterpillar xs = some C ∧ SameTree T C

def Opposite {n : ℕ} (T U : Tree (Fin n)) : Prop :=
  ∃ xs : List (Fin n), IsOrder xs ∧ HasOrder T xs ∧ HasOrder U xs.reverse

end NodalDiameter
