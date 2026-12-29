module

public import PairwiseBlob.RoutesDefs
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

/-- A rooted DAG with labelled terminal leaves and binary branching.
Unary vertices and vertices with no labelled descendant are permitted. -/
structure Model (α V : Type) extends DAG V where
  root : V
  taxon : α → V
  injective : Function.Injective taxon
  source : ∀ p, ¬edge p root
  incoming : ∀ v, v ≠ root → ∃ u, edge u v
  terminal : ∀ a v, ¬edge (taxon a) v
  pendant : ∀ a, ∃ u, edge u (taxon a) ∧ ∀ v, edge v (taxon a) → v = u
  binary : ∀ {u v w x}, edge u v → edge u w → v ≠ w → edge u x → x = v ∨ x = w
  tree_node : ∀ {u v w x y}, edge u v → edge u w → v ≠ w →
    edge x u → edge y u → x = y

variable {α V : Type} [DecidableEq V]

def Model.Active (N : Model α V) (Y : Finset α) (v : V) :=
  ∃ a ∈ Y, Reaches N.toDAG v (N.taxon a)

/-- One arc crosses a colouring of the ancestor graph on Y.
The endpoint colours orient the leaf split. -/
def Model.Boundary (N : Model α V) (Y : Finset α) (U : V → Prop) :=
  ∃ u v, N.edge u v ∧ N.Active Y v ∧ ¬(U u ↔ U v) ∧
    ∀ x y, N.edge x y → N.Active Y y → ¬(U x ↔ U y) → x = u ∧ y = v

structure Model.Split [DecidableEq α] (N : Model α V) (Y A : Finset α) : Prop where
  sub : A ⊆ Y
  pos : A.Nonempty
  neg : (Y \ A).Nonempty
  cut : ∃ U, N.Boundary Y U ∧ ∀ a ∈ Y, U (N.taxon a) ↔ a ∈ A

end PairwiseBlob.Network
