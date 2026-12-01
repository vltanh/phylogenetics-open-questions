module
public import Mathlib
public section

namespace LcaSubset

abbrev Pair (X : Type) := Finset X
abbrev Obs (X : Type) := Pair X × Pair X
abbrev Table (X : Type) := Finset (Obs X)

def legal {X : Type} (p : Pair X) : Prop := 1 ≤ p.card ∧ p.card ≤ 2
def valid {X : Type} (r : Table X) : Prop :=
  ∀ e ∈ r, legal e.1 ∧ legal e.2

/-- Reachability order goes from a descendant to an ancestor. Its strict
Hasse diagram is a DAG with exactly the labelled minimal elements as leaves. -/
structure Model (X : Type) where
  size : Nat
  leaf : X ↪ Fin size
  below : Fin size → Fin size → Prop
  refl : ∀ v, below v v
  transitive : Transitive below
  antisymm : ∀ u v, below u v → below v u → u = v
  terminal : ∀ v, (∀ u, below u v → u = v) ↔ ∃ x, leaf x = v

def leastAt {X : Type} (g : Model X) (p : Pair X) (v : Fin g.size) : Prop :=
  (∀ x ∈ p, g.below (g.leaf x) v) ∧
  ∀ w, (∀ x ∈ p, g.below (g.leaf x) w) → g.below v w

def used {X : Type} (s : Table X) (p : Pair X) : Prop :=
  p.card = 1 ∨ ∃ e ∈ s, p = e.1 ∨ p = e.2

def returns {X : Type} (s : Table X) (p q : Pair X) : Prop :=
  Relation.TransGen (fun i j => (i,j) ∈ s) q p

def realizes {X : Type} (g : Model X) (s : Table X) : Prop :=
  valid s ∧ (∀ p, used s p → ∃ v, leastAt g p v) ∧
  ∀ e ∈ s, ∀ u v, leastAt g e.1 u → leastAt g e.2 v →
    (returns s e.1 e.2 → u = v) ∧
    (¬ returns s e.1 e.2 → g.below u v ∧ u ≠ v)

def feasible {X : Type} (s : Table X) : Prop := ∃ g : Model X, realizes g s

inductive Taxon (V : Type)
| anchor | a (i : V) | b (i : V) | c (i : V)
deriving DecidableEq, Fintype

open Taxon
variable {V : Type} [DecidableEq V]
def leftPair (i : V) : Pair (Taxon V) := {anchor,a i}
def rightPair (i : V) : Pair (Taxon V) := {anchor,b i}
def guard (i : V) : Obs (Taxon V) := ({b i,c i},leftPair i)
def link (e : V × V) : Obs (Taxon V) := (leftPair e.1,rightPair e.2)

def encode [Fintype V] (arcs : Finset (V × V)) : Table (Taxon V) :=
  Finset.univ.image guard ∪ arcs.image link

def acyclic {A : Type} (edges : A → A → Prop) : Prop :=
  ∀ a, ¬ Relation.TransGen edges a a

def splitEdges (s : Table (Taxon V)) (x y : V × Bool) : Prop :=
  (x.2 = false ∧ y = (x.1,true) ∧ guard x.1 ∈ s) ∨
  (x.2 = true ∧ y.2 = false ∧ link (x.1,y.1) ∈ s)

def feedback (arcs : Finset (V × V)) (f : Finset V) : Prop :=
  acyclic (fun i j => (i,j) ∈ arcs ∧ i ∉ f ∧ j ∉ f)

def cover (edges : Finset (V × V)) (c : Finset V) : Prop :=
  ∀ e ∈ edges, e.1 ∈ c ∨ e.2 ∈ c

def bidirect (edges : Finset (V × V)) := edges ∪ edges.image Prod.swap

def weight {X : Type} (w : Obs X → Nat) (r : Table X) : Nat := ∑ e ∈ r, w e

noncomputable def eligible {X : Type} (r : Table X) : Table X := by
  classical
  exact r.filter fun e => e.1 = e.2 ∨ e.2.card = 2

/-- Shallow-to-deep permutation of a binary caterpillar. Each proper pair has
spine depth equal to the earlier leaf position. Strict ancestry for a singleton
also includes the leaf at the same branching position as the ancestor. -/
noncomputable def first {X : Type} [Fintype X] (o : X ≃ Fin (Fintype.card X))
    (p : Pair X) : Nat := by
  classical
  exact if h : p.Nonempty then p.inf' h (fun x => (o x).val) else 0

def orderFits {X : Type} [Fintype X] (o : X ≃ Fin (Fintype.card X)) (e : Obs X) : Prop :=
  e.1 = e.2 ∨ (e.2.card = 2 ∧
    ((e.1.card = 1 ∧ first o e.2 ≤ first o e.1) ∨ (e.1.card = 2 ∧ first o e.2 < first o e.1)))

noncomputable def picked {X : Type} [Fintype X] (o : X ≃ Fin (Fintype.card X)) (r : Table X) : Table X := by
  classical
  exact r.filter (orderFits o)

end LcaSubset

namespace LcaSubsetChallenge
open LcaSubset

theorem split_criterion {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode arcs) :
    feasible s ↔ acyclic (splitEdges s) := by
  sorry

theorem witness_order {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode arcs) (ok : acyclic (splitEdges s)) :
    ∃ o : Taxon V ≃ Fin (Fintype.card (Taxon V)), ∀ e ∈ s, orderFits o e := by
  sorry

theorem feedback_threshold {V : Type} [Fintype V] [DecidableEq V]
    (arcs : Finset (V × V)) (simple : ∀ e ∈ arcs, e.1 ≠ e.2) (t : Nat) :
    (∃ s : Table (Taxon V), s ⊆ encode arcs ∧ feasible s ∧ (encode arcs).card ≤ s.card + t) ↔
      ∃ f : Finset V, feedback arcs f ∧ f.card ≤ t := by
  sorry

theorem cover_transfer {V : Type} [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (s : Table (Taxon V)) (sub : s ⊆ encode (bidirect edges)) (ok : feasible s) :
    ∃ c : Finset V, cover edges c ∧ c.card + s.card ≤ (encode (bidirect edges)).card := by
  sorry

theorem weighted_caterpillar {X : Type} [Fintype X] [Nonempty X]
    (r : Table X) (hr : valid r) (w : Obs X → Nat) :
    ∃ o : X ≃ Fin (Fintype.card X), feasible (picked o r) ∧
      weight w (eligible r) ≤ 3 * weight w (picked o r) := by
  sorry

end LcaSubsetChallenge
