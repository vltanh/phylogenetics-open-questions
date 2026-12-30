module

public import SignedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def parentPair (N : Network) (e : Arc) (h : ℕ) : Prop :=
  h ∈ N.reticulations ∧ N.parents h = {e.1,e.2}

def triangle (N : Network) (u v : ℕ) : Prop := (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs

def mixedAt (N : Network) (label : Character) (u v : ℕ) : Prop :=
  ∃ h, parentPair N (u,v) h ∧ hasColor N label h 0 = 1 ∧ hasColor N label h 1 = 1

def near (N : Network) (h : ℕ) : Prop :=
  ∃ u v, N.parents h = {u,v} ∧ triangle N u v

def flipRules (N : Network) (label : Character) (p : Assignment) : Prop :=
  (∀ u ∈ free N, ∀ v ∈ free N, (u,v) ∈ N.arcs → ¬ mixedAt N label u v → p u = p v) ∧
  ∀ u v h, parentPair N (u,v) h → ¬ triangle N u v → p u ≠ p v

/-- The tree edge entering v separates the two parents of h. -/
def separates (N : Network) (v h : ℕ) : Prop :=
  ∃ u w, N.parents h = {u,w} ∧
    ReflTransGen (treeArc N) v u ∧ ¬ ReflTransGen (treeArc N) v w

/-- Distinct fundamental cycles have disjoint tree edges. -/
def disjointGalls (N : Network) : Prop :=
  ∀ h ∈ N.reticulations, ∀ k ∈ N.reticulations, ∀ u v,
    treeArc N u v → separates N v h → separates N v k → h = k

end SignedParsimony
