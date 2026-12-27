module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Extension.Linear
public import Mathlib.Tactic
public section

namespace LcaSubset

abbrev Pair (X : Type) := Finset X
abbrev Obs (X : Type) := Pair X × Pair X
abbrev Table (X : Type) := Finset (Obs X)

@[expose] def legal {X : Type} (p : Pair X) : Prop := 1 ≤ p.card ∧ p.card ≤ 2
@[expose] def valid {X : Type} (r : Table X) : Prop :=
  ∀ e ∈ r, legal e.1 ∧ legal e.2

/-- Reachability order goes from a descendant to an ancestor. Its strict
Hasse diagram is a DAG with exactly the labelled minimal elements as leaves. -/
structure Model (X : Type) where
  size : Nat
  leaf : X ↪ Fin size
  below : Fin size → Fin size → Prop
  refl : ∀ v, below v v
  transitive : ∀ {u v w}, below u v → below v w → below u w
  antisymm : ∀ u v, below u v → below v u → u = v
  terminal : ∀ v, (∀ u, below u v → u = v) ↔ ∃ x, leaf x = v

@[expose] def leastAt {X : Type} (g : Model X) (p : Pair X) (v : Fin g.size) : Prop :=
  (∀ x ∈ p, g.below (g.leaf x) v) ∧
  ∀ w, (∀ x ∈ p, g.below (g.leaf x) w) → g.below v w

@[expose] def used {X : Type} (s : Table X) (p : Pair X) : Prop :=
  p.card = 1 ∨ ∃ e ∈ s, p = e.1 ∨ p = e.2

@[expose] def returns {X : Type} (s : Table X) (p q : Pair X) : Prop :=
  Relation.TransGen (fun i j => (i,j) ∈ s) q p

@[expose] def realizes {X : Type} (g : Model X) (s : Table X) : Prop :=
  valid s ∧ (∀ p, used s p → ∃ v, leastAt g p v) ∧
  ∀ e ∈ s, ∀ u v, leastAt g e.1 u → leastAt g e.2 v →
    (returns s e.1 e.2 → u = v) ∧
    (¬ returns s e.1 e.2 → g.below u v ∧ u ≠ v)

@[expose] def feasible {X : Type} (s : Table X) : Prop := ∃ g : Model X, realizes g s

inductive Taxon (V : Type)
| anchor | a (i : V) | b (i : V) | c (i : V)
deriving DecidableEq, Fintype

open Taxon
variable {V : Type} [DecidableEq V]
@[expose] def leftPair (i : V) : Pair (Taxon V) := {anchor,a i}
@[expose] def rightPair (i : V) : Pair (Taxon V) := {anchor,b i}
@[expose] def guard (i : V) : Obs (Taxon V) := ({b i,c i},leftPair i)
@[expose] def link (e : V × V) : Obs (Taxon V) := (leftPair e.1,rightPair e.2)

@[expose] def encode [Fintype V] (arcs : Finset (V × V)) : Table (Taxon V) :=
  Finset.univ.image guard ∪ arcs.image link

@[expose] def acyclic {A : Type} (edges : A → A → Prop) : Prop :=
  ∀ a, ¬ Relation.TransGen edges a a

@[expose] def splitEdges (s : Table (Taxon V)) (x y : V × Bool) : Prop :=
  (x.2 = false ∧ y = (x.1,true) ∧ guard x.1 ∈ s) ∨
  (x.2 = true ∧ y.2 = false ∧ link (x.1,y.1) ∈ s)

@[expose] def feedback (arcs : Finset (V × V)) (f : Finset V) : Prop :=
  acyclic (fun i j => (i,j) ∈ arcs ∧ i ∉ f ∧ j ∉ f)

@[expose] def cover (edges : Finset (V × V)) (c : Finset V) : Prop :=
  ∀ e ∈ edges, e.1 ∈ c ∨ e.2 ∈ c

@[expose] def bidirect (edges : Finset (V × V)) := edges ∪ edges.image Prod.swap

end LcaSubset
