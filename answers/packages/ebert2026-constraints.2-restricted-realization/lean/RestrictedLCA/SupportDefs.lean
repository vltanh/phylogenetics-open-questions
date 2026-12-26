module

public import RestrictedLCA.GeometryDefs

@[expose] public noncomputable section

namespace RestrictedLCA

variable {V : Type} [PartialOrder V]

/-- Selected vertices index the labels of the new cluster system. -/
def principal (S : Set V) (u : V) : Set V := {x | x ∈ S ∧ x ≤ u}

def tagged (S : Set V) : Set (Set V) :=
  {A | A = S ∨ (∃ x ∈ S, A = {x}) ∨ ∃ u ∈ S, A = principal S u}

def tips (u : V) : Set V := {x | IsMin x ∧ x ≤ u}

end RestrictedLCA
