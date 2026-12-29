module

public import Mathlib

@[expose] public section

namespace SoftwiredCounting

/-- Ancestry on the surviving vertices after suppression. -/
structure Hierarchy {V X : Type} [PartialOrder V] (leaf : X → V) : Prop where
  inhabited : ∀ v, ∃ i, v ≤ leaf i
  chain : ∀ u v i, u ≤ leaf i → v ≤ leaf i → u ≤ v ∨ v ≤ u
  fork : ∀ u v, u < v → ∃ i, u ≤ leaf i ∧ ¬ v ≤ leaf i
  terminal : ∀ i v, leaf i ≤ v → v = leaf i

noncomputable def subtree {V X : Type} [PartialOrder V] [Fintype X]
    (leaf : X → V) (v : V) : Finset X := by
  classical
  exact Finset.univ.filter fun i => v ≤ leaf i

noncomputable def treeKey {V X : Type} [PartialOrder V] [Fintype V] [Fintype X]
    (leaf : X → V) : Finset (Finset X) := by
  classical
  exact Finset.univ.image (subtree leaf)

def multiplicity {α β : Type} [DecidableEq β] (S : Finset α) (key : α → β) (x : β) : ℕ :=
  (S.filter fun i => key i = x).card

end SoftwiredCounting
