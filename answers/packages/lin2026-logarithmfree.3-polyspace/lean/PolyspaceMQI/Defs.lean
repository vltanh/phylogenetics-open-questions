module

public import Mathlib

@[expose] public section

open scoped BigOperators
namespace PolyspaceMQI

inductive RTree (α : Type*) where
  | leaf : α → RTree α
  | fork : RTree α → RTree α → RTree α

def RTree.labels {α : Type*} [DecidableEq α] : RTree α → Finset α
  | .leaf a => {a}
  | .fork a b => a.labels ∪ b.labels

def RTree.unique {α : Type*} [DecidableEq α] : RTree α → Prop
  | .leaf _ => True
  | .fork a b => a.unique ∧ b.unique ∧ Disjoint a.labels b.labels

def RTree.clade {α : Type*} [DecidableEq α] (D : Finset α) : RTree α → Prop
  | .leaf a => D = {a}
  | .fork a b => D = a.labels ∪ b.labels ∨ a.clade D ∨ b.clade D

def joinSome {α : Type*} : Option (RTree α) → Option (RTree α) → Option (RTree α)
  | some a, some b => some (.fork a b)
  | some a, none => some a
  | none, some b => some b
  | none, none => none

def RTree.restrict {α : Type*} [DecidableEq α] (C : Finset α) : RTree α → Option (RTree α)
  | .leaf a => if a ∈ C then some (.leaf a) else none
  | .fork a b => joinSome (a.restrict C) (b.restrict C)

def RTree.graft {α : Type*} [DecidableEq α] (outside : RTree α) (x : α)
    (inside : RTree α) : RTree α :=
  match outside with
  | .leaf a => if a = x then inside else .leaf a
  | .fork a b => .fork (a.graft x inside) (b.graft x inside)

def expand {α β : Type*} [DecidableEq β] (pieces : α → Finset β) (C : Finset α) : Finset β :=
  C.biUnion pieces

def RTree.score {α β : Type*} [DecidableEq α] [DecidableEq β]
    (pieces : α → Finset β) (charge : Finset β → Finset β → ℕ) : RTree α → ℕ
  | .leaf _ => 0
  | .fork a b =>
      a.score pieces charge + b.score pieces charge + charge (expand pieces a.labels) (expand pieces b.labels)

end PolyspaceMQI
