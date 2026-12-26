module

public import LevelOneTriples.SplitDefs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset

def kMark (b : Bool) (i : ℕ) : Taxon :=
  if i = 0 then (if b then .b else .a) else .dummy (3*i + b.toNat)

def kDrop (i : ℕ) : Taxon :=
  if i = 0 then .bottom else .dummy (3*i + 2)

def kTaxa (k : ℕ) (O : Finset Taxon) : Finset Taxon :=
  insert Taxon.sentinel (O ∪ ((range k).image (kMark false) ∪
    (range k).image (kMark true) ∪ (range k).image kDrop))

structure KForces (G : Network) (k : ℕ) (O : Finset Taxon) : Prop where
  lanes : ∀ b, ∀ i < k, ∀ j < k, i ≠ j → ∀ ℓ < k,
    Displays G ⟨kMark b i,kMark b j,kMark (!b) ℓ⟩
  links : ∀ b, ∀ i < k, ∀ j < k, i ≠ j →
    Displays G ⟨kMark b i,kDrop i,kMark b j⟩
  pairs : ∀ x ∈ truthLeaves O, ∀ y ∈ truthLeaves O, x ≠ y →
    Displays G ⟨x,y,.sentinel⟩
  left : ∀ i < k, ∀ x ∈ O, Displays G ⟨kMark false i,x,.sentinel⟩
  drops : ∀ i < k, ∀ x ∈ O, Displays G ⟨kDrop i,x,.sentinel⟩
  outside : ∀ x ∈ O, ¬ Displays G ⟨.a,.b,x⟩
  near : ∀ x ∈ O, ¬ Displays G ⟨.a,.bottom,x⟩
  apart : ∀ i < k, ∀ x ∈ O, ¬ Displays G ⟨kDrop i,x,kMark false i⟩

def KGlobal (G : Network) (k : ℕ) : Prop :=
  (∑ v ∈ G.vertices, (G.indeg v - 1)) ≤ k

end LevelOneTriples
