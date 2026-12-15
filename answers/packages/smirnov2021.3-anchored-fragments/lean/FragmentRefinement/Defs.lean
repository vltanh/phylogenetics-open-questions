module
public import Mathlib

@[expose] public noncomputable section
namespace FragmentRefinement

inductive DepthTree (X : Type*) where
  | leaf (name : X) (height : ℝ)
  | fork (height : ℝ) (left right : DepthTree X)

variable {X : Type*} [DecidableEq X]

def DepthTree.leaves : DepthTree X → Finset X
  | .leaf name _ => {name}
  | .fork _ left right => left.leaves ∪ right.leaves

def DepthTree.height : DepthTree X → ℝ
  | .leaf _ h | .fork h _ _ => h

def DepthTree.positive (tree : DepthTree X) (lower : ℝ) : Prop :=
  match tree with
  | .leaf _ h => lower < h
  | .fork h left right => lower < h ∧ Disjoint left.leaves right.leaves ∧
      left.positive h ∧ right.positive h

def DepthTree.leafHeight (q : X) : DepthTree X → Option ℝ
  | .leaf x h => if x = q then some h else none
  | .fork _ left right => (left.leafHeight q).orElse (fun _ => right.leafHeight q)

def DepthTree.lcaHeight (a b : X) : DepthTree X → Option ℝ
  | .leaf _ _ => none
  | .fork h left right =>
    if a ∈ left.leaves then
      if b ∈ left.leaves then left.lcaHeight a b
      else if b ∈ right.leaves then some h else none
    else if a ∈ right.leaves then
      if b ∈ right.leaves then right.lcaHeight a b
      else if b ∈ left.leaves then some h else none
    else none

abbrev Observations (X : Type*) := X → X → Option ℝ

def Realizes (C : Finset X) (lower : ℝ) (tip : X → ℝ)
    (observed : Observations X) (tree : DepthTree X) : Prop :=
  tree.leaves = C ∧ tree.positive lower ∧
    (∀ x ∈ C, tree.leafHeight x = some (tip x)) ∧
    (∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, observed i j = some v →
      tree.lcaHeight i j = some v)

def SymmetricData (observed : Observations X) : Prop :=
  ∀ i j : X, observed i j = observed j i

def EdgeOn (C : Finset X) (observed : Observations X) (a b : X) : Prop :=
  a ∈ C ∧ b ∈ C ∧ a ≠ b ∧ ∃ v, observed a b = some v

def Component (C : Finset X) (observed : Observations X) (a : X) : Finset X :=
  by
    classical
    exact C.filter fun b => Relation.ReflTransGen (EdgeOn C observed) a b

def componentCount (C : Finset X) (observed : Observations X) : ℕ :=
  (C.image (Component C observed)).card

def IsPartitionSide (C A : Finset X) : Prop :=
  A ⊆ C ∧ A.Nonempty ∧ (C \ A).Nonempty

def RootSplit (C A : Finset X) (lower : ℝ) (tip : X → ℝ)
    (observed : Observations X) : Prop :=
  IsPartitionSide C A ∧ ∃ r left right,
    left.leaves = A ∧ right.leaves = C \ A ∧
      Realizes C lower tip observed (.fork r left right)

def KnownMin (C : Finset X) (observed : Observations X) (w : ℝ) : Prop :=
  (∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ observed i j = some w) ∧
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ h, observed i j = some h → w ≤ h

/-- Edges higher than the minimum must lie within one child and
edges at the minimum must cross. This is a coloring of the quotient. -/
def BoundColoring (C A : Finset X) (tip : X → ℝ)
    (observed : Observations X) (w : ℝ) : Prop :=
  KnownMin C observed w ∧ (∀ i ∈ C, w < tip i) ∧
    ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ h, observed i j = some h →
      ((i ∈ A ↔ j ∈ A) ↔ w < h)

def EarlySplit (C A : Finset X) (observed : Observations X) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ h, observed i j = some h →
    (i ∈ A ↔ j ∈ A)

def UniqueSplit (C : Finset X) (lower : ℝ) (tip : X → ℝ)
    (observed : Observations X) : Prop :=
  ∀ A B, RootSplit C A lower tip observed → RootSplit C B lower tip observed →
    A = B ∨ A = C \ B

def shallowDepth : Fin 3 → ℝ := ![3, 3, 1]
def deepDepth : Fin 3 → ℝ := ![3, 3, 3]

def onlyPair : Observations (Fin 3) :=
  fun a b => if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then some 2 else none

end FragmentRefinement
