module

public import FoldingGap.ClusterDefs

@[expose] public section

namespace FoldingGap

variable {V S : Type}

/-- Distinct first steps of selected paths to two endpoints. -/
def Branch (D : V → V → Prop) (x p q : V) :=
  ∃ u v, D x u ∧ D x v ∧ u ≠ v ∧
    Relation.ReflTransGen D u p ∧ Relation.ReflTransGen D v q

/-- The arcs remaining in a subdivision of the reduced rooted triple.
Each retained arc lies on a path from the upper branch to a specified leaf.
The parent constraint prevents different branches from rejoining. -/
def Subdivision (N : Graph V S) (a b c : S) :=
  Three a b c ∧ ∃ (D : V → V → Prop) (x y : V),
    (∀ u v, D u v → Arc N u v) ∧
    (∀ u v w, D u w → D v w → u = v) ∧
    Branch D x y (N.leaf c) ∧ Branch D y (N.leaf a) (N.leaf b) ∧
    ∀ u v, D u v → Relation.ReflTransGen D x u ∧
      (Relation.ReflTransGen D v (N.leaf a) ∨ Relation.ReflTransGen D v (N.leaf b) ∨
       Relation.ReflTransGen D v (N.leaf c))

end FoldingGap
