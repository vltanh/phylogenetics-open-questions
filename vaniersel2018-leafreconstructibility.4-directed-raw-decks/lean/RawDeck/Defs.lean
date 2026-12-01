import Mathlib

open scoped BigOperators

/-! Finite directed multigraphs: internal names and labels are separate sorts.
A label has exactly one parent. Internal parallel arcs are retained as repeated
entries of the parent multiset. -/
-- BEGIN SHARED DEFINITIONS
namespace RawDeck

structure Diagram where
  vertices : Finset ℕ
  labels : Finset ℕ
  parents : ℕ → Multiset ℕ
  leafParent : ℕ → ℕ

def coreParents (G : Diagram) : Multiset ℕ := ∑ v ∈ G.vertices, G.parents v
def leafParents (G : Diagram) : Multiset ℕ := ∑ x ∈ G.labels, {G.leafParent x}
def allParents (G : Diagram) : Multiset ℕ := coreParents G + leafParents G
def indegree (G : Diagram) (v : ℕ) : ℕ := (G.parents v).card
def outdegree (G : Diagram) (v : ℕ) : ℕ := (allParents G).count v
def children (G : Diagram) (v : ℕ) : Finset ℕ :=
  G.labels.filter (fun x => G.leafParent x = v)

structure Valid (G : Diagram) : Prop where
  parent_mem : ∀ x ∈ G.labels, G.leafParent x ∈ G.vertices
  internal_mem : ∀ v ∈ G.vertices, ∀ u ∈ G.parents v, u ∈ G.vertices
  outside : ∀ v ∉ G.vertices, G.parents v = 0
  no_sink : ∀ v ∈ G.vertices, 0 < outdegree G v
  no_unary : ∀ v ∈ G.vertices, indegree G v = 1 → outdegree G v ≠ 1
  acyclic : ∃ height : ℕ → ℕ,
    ∀ v ∈ G.vertices, ∀ u ∈ G.parents v, height u < height v

def Rooted (G : Diagram) : Prop :=
  ∃ r ∈ G.vertices, indegree G r = 0 ∧
    ∀ v ∈ G.vertices, indegree G v = 0 → v = r

noncomputable def predecessor (G : Diagram) (v : ℕ) : ℕ :=
  if h : (G.parents v).card = 1 then
    Classical.choose (Multiset.card_eq_one.mp h)
  else 0

def suppresses (G : Diagram) (x : ℕ) : Prop :=
  indegree G (G.leafParent x) = 1 ∧ outdegree G (G.leafParent x) = 2

def redirect (p q v : ℕ) : ℕ := if v = p then q else v

noncomputable def card (G : Diagram) (x : ℕ) : Diagram := by
  classical
  exact
    let p := G.leafParent x
    let q := predecessor G p
    let S := if suppresses G x then G.vertices.erase p else G.vertices
    { vertices := S
      labels := G.labels.erase x
      parents := fun v => if v ∈ S then
        if suppresses G x then (G.parents v).map (redirect p q)
        else G.parents v
        else 0
      leafParent := fun y => if suppresses G x then redirect p q (G.leafParent y)
        else G.leafParent y }

def Siblings (G : Diagram) (x y : ℕ) : Prop :=
  G.leafParent x = G.leafParent y

structure IsIso (e : Equiv.Perm ℕ) (G H : Diagram) : Prop where
  vertices : ∀ v, v ∈ G.vertices ↔ e v ∈ H.vertices
  labels : G.labels = H.labels
  parents : ∀ v ∈ G.vertices, (G.parents v).map e = H.parents (e v)
  leafParent : ∀ x ∈ G.labels, e (G.leafParent x) = H.leafParent x

def Equivalent (G H : Diagram) : Prop := ∃ e, IsIso e G H

def SameCards (G H : Diagram) (D : Finset ℕ) : Prop :=
  G.labels = H.labels ∧ ∀ x ∈ D, Equivalent (card G x) (card H x)

def Determines (G : Diagram) (D : Finset ℕ) : Prop :=
  ∀ H : Diagram, Valid H → SameCards G H D → Equivalent G H

def remainder (G : Diagram) (x : ℕ) : Multiset ℕ :=
  (∑ v ∈ G.vertices.erase (G.leafParent x), G.parents v) +
    ∑ y ∈ G.labels.erase x, {G.leafParent y}

end RawDeck
-- END SHARED DEFINITIONS

