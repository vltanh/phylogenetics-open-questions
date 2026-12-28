module

public import NearStack.Graph

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

structure Cut (N : Network) (D : Finset ℤ) (b : ℤ) : Prop where
  keep : N.root ∉ D
  labels : ∀ x ∈ N.leaves, x ∈ D ↔ x = b
  next : ∀ {x u}, x ∉ D → rel N.arcs x u → u ∈ D →
    ∃ y, y ∉ D ∧ rel N.arcs u y
  front : ∀ {u y}, u ∈ D → y ∉ D → rel N.arcs u y →
    N.inDegree u = 1 ∧ N.inDegree y = 1 ∧
    (∀ x, rel N.arcs x u → x ∉ D) ∧
    (∀ z, z ∉ D → rel N.arcs u z → y = z) ∧ ¬ N.ReticChild y

structure Trim (N K : Network) (D : Finset ℤ) (b : ℤ) : Prop where
  nodes : K.nodes = N.nodes \ D
  leaves : K.leaves = N.leaves.erase b
  edges : ∀ x y, rel K.arcs x y ↔ x ∉ D ∧ y ∉ D ∧
    (rel N.arcs x y ∨ ∃ u ∈ D, rel N.arcs x u ∧ rel N.arcs u y)
  degree : ∀ y, y ∉ D → K.inDegree y = N.inDegree y
  child : ∀ y, y ∉ D → (K.ReticChild y ↔ N.ReticChild y)
  normal : K.Normal
  siblings : K.NoNearSiblings
  root : K.root = N.root

end NearStackProof
