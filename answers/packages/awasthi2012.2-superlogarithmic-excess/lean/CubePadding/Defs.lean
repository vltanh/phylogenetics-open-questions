module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

public section

namespace CubePadding

abbrev Word (α : Type*) := Finset α
abbrev EdgeSet (V : Type*) := Finset (V × V)
abbrev ProductWord (α β : Type*) := Word α × Word β

variable {α β V : Type*} [DecidableEq α] [DecidableEq β]

@[expose] def Toggle (a : α) (x y : Word α) : Prop :=
  (a ∈ x ↔ a ∉ y) ∧ ∀ b ≠ a, (b ∈ x ↔ b ∈ y)

@[expose] def UnitEdge (x y : Word α) : Prop := ∃ a, Toggle a x y

@[expose] def ProductEdge (x y : ProductWord α β) : Prop :=
  (UnitEdge x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ UnitEdge x.2 y.2)

@[expose] def Adj (edges : EdgeSet V) (x y : V) : Prop :=
  (x, y) ∈ edges ∨ (y, x) ∈ edges

abbrev Reach (edges : EdgeSet V) := Relation.ReflTransGen (Adj edges)

@[expose] def Spans (unit : V → V → Prop) (root : V) (terminals : Finset V) (edges : EdgeSet V) : Prop :=
  (∀ e ∈ edges, unit e.1 e.2) ∧ ∀ t ∈ terminals, Reach edges root t

@[expose] def liftWord (β : Type*) (x : Word α) : ProductWord α β := (x, ∅)

@[expose] def freshWord (α : Type*) (b : β) : ProductWord α β := (∅, {b})

@[expose] def productRoot (α β : Type*) : ProductWord α β := (∅, ∅)

@[expose] def pad (terminals : Finset (Word α)) [Fintype β] : Finset (ProductWord α β) :=
  terminals.image (liftWord β) ∪ (Finset.univ : Finset β).image (freshWord α)

end CubePadding
