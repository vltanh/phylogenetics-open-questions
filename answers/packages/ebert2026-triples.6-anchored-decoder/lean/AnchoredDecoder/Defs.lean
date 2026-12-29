module

public import Mathlib

@[expose] public section

namespace AnchoredDecoder

/-- The source's strict LCA-based display rule, on unique pairwise LCA data. -/
def anchored {Leaf Vertex : Type*} (lca : Leaf → Leaf → Vertex)
    (below : Vertex → Vertex → Prop) (x y z : Leaf) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ below (lca x y) (lca x z)

/-- In the complement of the root-pair graph of a block sector, hybrid-descendant
leaves are adjacent to everything and each remaining skeleton branch is a clique.
The relation is written with reflexive edges to avoid a separate diagonal case. -/
def sectorRelation {Leaf Branch : Type*} (hybrid : Leaf → Prop)
    (branch : Leaf → Branch) (x y : Leaf) : Prop :=
  hybrid x ∨ hybrid y ∨ branch x = branch y

end AnchoredDecoder
