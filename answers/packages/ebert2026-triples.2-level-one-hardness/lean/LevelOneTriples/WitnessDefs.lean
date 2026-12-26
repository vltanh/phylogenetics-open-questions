module

public import LevelOneTriples.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Taxon Finset

def priority : Taxon → ℕ
  | .a | .b => 0
  | .occurrence _ j => if j = 1 then 1 else 2
  | _ => 2

def Ordered (G : Network) (O : Finset Taxon) (c : Taxon → Bool) : Prop :=
  ∀ x ∈ ({Taxon.a, Taxon.b} ∪ O), ∀ y ∈ ({Taxon.a, Taxon.b} ∪ O),
    ∀ z ∈ ({Taxon.a, Taxon.b} ∪ O), Displays G ⟨x,y,z⟩ →
      c x = c y ∧ (c x = c z → priority z ≤ priority x ∧ priority z ≤ priority y)

def Auxiliary (O : Finset Taxon) (c : Taxon → Bool) : Prop :=
  c .a = false ∧ c .b = true ∧
  (∀ x ∈ O, x ≠ .a ∧ x ≠ .b ∧ x ≠ .sentinel ∧ x ≠ .bottom ∧ ∀ i, x ≠ .dummy i) ∧
  ∀ b, ∃ x ∈ O, c x = b

def treeAnchors (degree : ℕ) : Finset Taxon :=
  {Taxon.a, Taxon.b} ∪ (range (degree-2)).image Taxon.dummy

end LevelOneTriples
