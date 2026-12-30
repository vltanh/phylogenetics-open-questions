module

public import PairwiseBlob.GraphDefs

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type}

def Joined (N : Model α V) (P : Finset V) (t : V) :=
  ∀ z ∈ P, z ≠ t → ∃ y ∈ P, N.edge y z

def Mixed (N : Model α V) (A B : Finset α) (P : Finset V) :=
  (∃ a ∈ A, N.taxon a ∈ P) ∧ ∃ b ∈ B, N.taxon b ∈ P

def Separated (N : Model α V) (A B : Finset α) :=
  ∀ ⦃P Q u v⦄, Mixed N A B P → Mixed N A B Q → Joined N P u → Joined N Q v → ¬Disjoint P Q

end PairwiseBlob.Network
