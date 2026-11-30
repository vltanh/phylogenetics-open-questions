module
public import Mathlib

/-! The two shared definitions of the rooted split test used by the suppression
proof. The graph-level parent project imports their original SplitFilter module.
The selected Palomar project requires only Mathlib. -/
@[expose] public section
namespace LevelTwo
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Matrix (X : Type*) := X → X → ℤ
def BridgeTest (d : Matrix X) (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∉ A, ∀ w ∉ A,
    d x z + d y w = d x w + d y z ∧ d x y + d z w + 2 ≤ d x z + d y w
end LevelTwo
