module

public import LevelOneTriples.KDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

def Touch (G : Network) (C D : List Vertex) : Prop :=
  IsCycle G D ∧ ∃ u v : Vertex, u ≠ v ∧ u ∈ C ∧ v ∈ C ∧ u ∈ D ∧ v ∈ D

def Peak (G : Network) (C : List Vertex) (r : Vertex) : Prop :=
  r ∈ C ∧ ∀ v ∈ C, Reach G v r

def Cover (G : Network) (C : List Vertex) (R : Finset Vertex) : Prop :=
  ∀ D, ReflTransGen (Touch G) C D → IsCycle G D → ∀ r, Peak G D r → r ∈ R

def LevelAtMost (G : Network) (k : ℕ) : Prop :=
  ∀ C, IsCycle G C → ∃ R : Finset Vertex, Cover G C R ∧ (∑ v ∈ R, (G.indeg v - 1)) ≤ k

def kRequired (k : ℕ) (O : Finset Taxon) : Finset Triple :=
  let I := range k
  let T := truthLeaves O
  let lanes := Finset.univ.biUnion fun b : Bool => I.biUnion fun i =>
    (I.erase i).biUnion fun j => insert (⟨kMark b i,kDrop i,kMark b j⟩ : Triple)
      (I.image fun ℓ => (⟨kMark b i,kMark b j,kMark (!b) ℓ⟩ : Triple))
  let pairs := T.biUnion fun x => (T.erase x).image fun y => (⟨x,y,.sentinel⟩ : Triple)
  let drops := I.biUnion fun i => O.biUnion fun x =>
    ({⟨kMark false i,x,.sentinel⟩, ⟨kDrop i,x,.sentinel⟩} : Finset Triple)
  lanes ∪ pairs ∪ drops

def kForbidden (k : ℕ) (O : Finset Taxon) : Finset Triple :=
  O.biUnion fun x => insert (⟨.a,.b,x⟩ : Triple) (insert (⟨.a,.bottom,x⟩ : Triple)
    ((range k).image fun i => (⟨kDrop i,x,kMark false i⟩ : Triple)))

def kInstance (k n : ℕ) (clauses : List Clause) : Instance :=
  let O := others n clauses
  ⟨kTaxa k O,kRequired k O,kForbidden k O ∪ (booleanForbiddens (constraints n clauses)).toFinset⟩

end LevelOneTriples
