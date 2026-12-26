module
public import Mathlib

@[expose] public section

namespace ConstrainedBME

open scoped BigOperators

abbrev Vertex (n k : ℕ) := Sum (Fin n) (Fin k)

/-- Leaves are `inl` vertices, with labels on the entire taxon set.
    Internal vertices have no degree-two representatives. -/
structure PhyloTree (n : ℕ) where
  internalCount : ℕ
  graph : SimpleGraph (Vertex n internalCount)
  tree : graph.IsTree
  leafDegree : ∀ x : Fin n, Nat.card (graph.neighborSet (.inl x)) = 1
  internalDegree : ∀ v : Fin internalCount, 3 ≤ Nat.card (graph.neighborSet (.inr v))

variable {n : ℕ}

def PhyloTree.maxDegree (S : PhyloTree n) (k : ℕ) : Prop :=
  ∀ v : Fin S.internalCount, Nat.card (S.graph.neighborSet (.inr v)) ≤ k

def PhyloTree.Binary (T : PhyloTree n) : Prop := T.maxDegree 3

noncomputable def PhyloTree.internode (T : PhyloTree n) (x y : Fin n) : ℕ :=
  T.graph.dist (.inl x) (.inl y) - 1

/-- Both orientations of each split are present as complementary sides. -/
def PhyloTree.splitSide (T : PhyloTree n) (u v : Vertex n T.internalCount) : Set (Fin n) :=
  {x | (T.graph.deleteEdges {s(u, v)}).Reachable u (.inl x)}

def PhyloTree.splits (T : PhyloTree n) : Set (Set (Fin n)) :=
  {A | ∃ u v, T.graph.Adj u v ∧ A = T.splitSide u v}

def PhyloTree.Refines (T S : PhyloTree n) : Prop := S.splits ⊆ T.splits

def split (A : Set (Fin n)) : Set (Set (Fin n)) := {A, Aᶜ}

abbrev SplitSystem (n : ℕ) := Set (Set (Fin n))

def BinarySplitSystems (n : ℕ) := {U : SplitSystem n // ∃ T : PhyloTree n, T.Binary ∧ T.splits = U}

def Refinements (S : PhyloTree n) := {U : BinarySplitSystems n // S.splits ⊆ U.val}

/-- On binary trees a single split replacement is exactly one NNI. -/
def NNI (U W : SplitSystem n) : Prop :=
  ∃ central new, split central ⊆ U ∧ Disjoint (split central) (split new) ∧
    W = (U \ split central) ∪ split new

def PortProfiles (S : PhyloTree n) :=
  (v : Fin S.internalCount) → BinarySplitSystems (Nat.card (S.graph.neighborSet (.inr v)))

noncomputable def bme (D : Fin n → Fin n → ℚ) (T : PhyloTree n) : ℚ :=
  ∑ x : Fin n, ∑ y : Fin n,
    if x < y then D x y / (2 : ℚ) ^ T.internode x y else 0

abbrev Gene (n : ℕ) := {T : PhyloTree n // T.Binary}

noncomputable def geneMean (genes : List (Gene n)) (i j : Fin n) : ℚ :=
  if i = j then 0 else
    ((genes.map fun R => (R.val.internode i j : ℚ)).sum) / (genes.length : ℚ)

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def SimpleEdges (G : Edges n) : Prop := ∀ e ∈ G, e.1 < e.2

def cutSize (G : Edges n) (state : Fin n → Bool) : ℕ :=
  (G.filter fun e => state e.1 ≠ state e.2).card

def portWeight (state leaf : Bool) : ℚ := if state = leaf then 1/2 else 1/4

/-- The fixed path factors cancel, leaving two matched-label products per graph edge. -/
def cutScore (G : Edges n) (state : Fin n → Bool) (penalty : ℚ) : ℚ :=
  (n : ℚ) * penalty / 4 + ∑ e ∈ G,
    (portWeight (state e.1) false * portWeight (state e.2) false +
      portWeight (state e.1) true * portWeight (state e.2) true)

end ConstrainedBME
