module

public import Mathlib

namespace MergeFrontier

public section

open Finset

/-- First-port membership semantics of a component signature. -/
@[expose] def Inside {Vertex Port : Type*} [DecidableEq Port]
    (direction : Vertex → Vertex → Port)
    (signature : List (Vertex × Finset Port)) (v : Vertex) : Prop :=
  ∀ b ∈ signature, v = b.1 ∨ direction b.1 v ∈ b.2

/-- Boundary convention in the LvD paper, including the forced root. -/
@[expose] def Boundary {Vertex Edge : Type*} [DecidableEq Edge]
    (incident : Vertex → Edge → Prop) (root : Vertex)
    (component : Finset Edge) (v : Vertex) : Prop :=
  (∃ e ∈ component, incident v e) ∧
    (v = root ∨ ∃ e, e ∉ component ∧ incident v e)

inductive Shape where
  | leaf
  | merge (left right : Shape)

@[expose] def Shape.height : Shape → ℕ
  | .leaf => 0
  | .merge l r => max l.height r.height + 1

@[expose] def Shape.leaves : Shape → ℕ
  | .leaf => 1
  | .merge l r => l.leaves + r.leaves

@[expose] def Shape.lastDepth : Shape → ℕ
  | .leaf => 0
  | .merge _ r => r.lastDepth + 1

inductive Plan (Component : Type*) where
  | edge (component : Component)
  | join (component : Component) (left right : Plan Component)

@[expose] def Plan.root {C : Type*} : Plan C → C
  | .edge c => c
  | .join c _ _ => c

@[expose] def Plan.height {C : Type*} : Plan C → ℕ
  | .edge _ => 0
  | .join _ l r => max l.height r.height + 1

@[expose] def mergePrice {C : Type*} (segments : C → Bool) (left right : C) : ℕ :=
  if segments left && segments right then 1 else 0

@[expose] def Plan.expensive {C : Type*} (segments : C → Bool) : Plan C → ℕ
  | .edge _ => 0
  | .join _ l r => l.expensive segments + r.expensive segments + mergePrice segments l.root r.root

@[expose] def Legal {C : Type*} [DecidableEq C] (edge : C → Bool)
    (joins : C → Finset (C × C)) : Plan C → Prop
  | .edge c => edge c = true
  | .join c l r => (l.root, r.root) ∈ joins c ∧ Legal edge joins l ∧ Legal edge joins r

@[expose] def optimum {C : Type*} (edge segments : C → Bool)
    (joins : C → Finset (C × C)) : ℕ → C → WithTop ℕ
  | 0, c => if edge c then 0 else ⊤
  | h + 1, c => if edge c then 0 else
    (joins c).inf (fun pair => optimum edge segments joins h pair.1 +
      optimum edge segments joins h pair.2 +
      (mergePrice segments pair.1 pair.2 : WithTop ℕ))

end

end MergeFrontier
