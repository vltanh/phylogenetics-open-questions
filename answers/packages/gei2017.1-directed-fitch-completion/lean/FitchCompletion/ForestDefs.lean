module

public import FitchCompletion.OrderDefs
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace FitchCompletion

/-- Reflexive nonarcs form a preorder in which the successors of every point form a chain. -/
def ForestRelation {V : Type} (R : Digraph V) : Prop :=
  (∀ x, R x x) ∧
  (∀ x y z, R x y → R y z → R x z) ∧
  ∀ x y z, R x y → R x z → R y z ∨ R z y

def nonarcs {V : Type} (F : Digraph V) : Digraph V := fun x y => ¬ F x y

def coarsen {V : Type} (R : Digraph V) (u v : V) : Digraph V :=
  Relation.ReflTransGen (fun x y => R x y ∨ (x = u ∧ y = v))

def accepts {V : Type} [Fintype V] (G R : Digraph V) (k : ℕ) : Prop :=
  ∃ H, Fitch H ∧ Included H G ∧ Included R (nonarcs H) ∧ deletions G H ≤ k

end FitchCompletion
