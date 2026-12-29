module

public import NearStack.Defs

set_option autoImplicit false

@[expose] public section

namespace NearStack

/-- The graph obtained by deleting b and suppressing the indicated branch vertices. -/
def Network.Reduces (N K : Network) (D : Finset ℤ) (b : ℤ) : Prop :=
  K.root = N.root ∧ K.nodes = N.nodes \ D ∧ K.leaves = N.leaves.erase b ∧
    (∀ x y, rel K.arcs x y ↔ x ∉ D ∧ y ∉ D ∧
      (rel N.arcs x y ∨ ∃ u ∈ D, rel N.arcs x u ∧ rel N.arcs u y)) ∧
    K.Normal ∧ K.NoNearSiblings ∧
    (∀ x y z, K.HasTriple x y z ↔ N.HasTriple x y z ∧ x ≠ b ∧ y ≠ b ∧ z ≠ b)

end NearStack
