module

public import LevelTwoMarkers.Defs

@[expose] public section

namespace LevelTwoMarkers

abbrev Digraph (V : Type) := V → V → Prop

/-- Directed walk of positive length whose interior vertices lie in A. -/
inductive Route {V : Type} (G : Digraph V) (A : Set V) (t : V) : V → Prop where
  | edge {i} : G i t → Route G A t i
  | step {i j} : G i j → j ∈ A → Route G A t j → Route G A t i

def eraseUnary {V : Type} (G : Digraph V) (d : V) : Digraph V :=
  fun a b => a ≠ d ∧ b ≠ d ∧ (G a b ∨ G a d ∧ G d b)

/-- A contraction sequence fixing the root, the distinguished sink and a second leaf.
Edges are propositions, so parallel edges coalesce when a path is shortened. -/
def Reduce {V : Type} (r v z : V) (G H : Digraph V) : Prop :=
  ∃ d, r ≠ d ∧ v ≠ d ∧ z ≠ d ∧
    (∃ a, ∀ u, G u d ↔ u = a) ∧ (∃ b, ∀ u, G d u ↔ u = b) ∧
    H = eraseUnary G d

def Arm {V : Type} (G : Digraph V) (A : Set V) (r v a : V) : Prop :=
  G r a ∧ (a = v ∨ a ∈ A ∧ Route G A v a)

/-- The two root arcs start internally disjoint routes to the distinguished sink. -/
def SplitRoutes {V : Type} (G : Digraph V) (A B : Set V) (r v : V) : Prop :=
  ∃ a b, a ≠ b ∧ Arm G A r v a ∧ Arm G B r v b ∧ ∀ w, G r w → w = a ∨ w = b

end LevelTwoMarkers
