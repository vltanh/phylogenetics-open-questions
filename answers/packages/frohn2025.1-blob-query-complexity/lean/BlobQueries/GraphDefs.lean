module

public import BlobQueries.RoutesDefs
public import Mathlib.Data.Fintype.Sum

@[expose] public section

noncomputable section

namespace BlobQueries.Network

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

/-- One parent choice at every vertex other than the root. -/
structure Switch (N : Model α V) where
  parent : V → V
  valid : ∀ v, v ≠ N.root → N.edge (parent v) v

variable {N : Model α V}

def Switch.graph (σ : Switch N) : DAG V where
  edge x y := N.edge x y ∧ x = σ.parent y
  rank := N.rank
  rises h := N.rises h.1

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

variable [DecidableEq α]

def Model.Resolved (N : Model α V) (a b c d : α) :=
  N.Split {a,b,c,d} {a,b}

structure Model.Honest (N : Model α V) (O : QuartetRequest α → Answer) : Prop where
  first : ∀ {a b c d}, (QuartetRequest.mk a b c d).Valid →
    (O ⟨a,b,c,d⟩ = .first ↔ N.Resolved a b c d)
  second : ∀ {a b c d}, (QuartetRequest.mk a b c d).Valid →
    (O ⟨a,b,c,d⟩ = .second ↔ N.Resolved a c b d)
  third : ∀ {a b c d}, (QuartetRequest.mk a b c d).Valid →
    (O ⟨a,b,c,d⟩ = .third ↔ N.Resolved a d b c)

def Model.Common (N : Model α V) (Y A : Finset α) :=
  A ⊆ Y ∧ A.Nonempty ∧ (Y \ A).Nonempty ∧ ∀ σ : Switch N, ∃ v,
    (∀ a ∈ Y, Reaches σ.graph v (N.taxon a) ↔ a ∈ A) ∨
    (∀ a ∈ Y, Reaches σ.graph v (N.taxon a) ↔ a ∉ A)

end BlobQueries.Network
