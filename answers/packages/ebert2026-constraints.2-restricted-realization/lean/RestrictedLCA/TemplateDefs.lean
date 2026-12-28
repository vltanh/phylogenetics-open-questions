module

public import RestrictedLCA.GeometryDefs

@[expose] public noncomputable section

namespace RestrictedLCA

def Meets {X : Type} (C : Set (Set X)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty → A ∩ B ∈ C

def petals {X J : Type} (code : X → Option J) (j : J) : Set X :=
  {x | code x = none ∨ code x = some j}

def fan {X J : Type} (code : X → Option J) : Set (Set X) :=
  {A | A = Set.univ ∨ (∃ x, A = {x}) ∨ A = {x | code x = none} ∨
    ∃ j, A = petals code j}

inductive Mark (I : Type) where
  | anchor (b : Bool)
  | copy (i : I)
  | out (i : I)

def inside {I : Type} : Set (Mark I) :=
  {x | (∃ b, x = .anchor b) ∨ (∃ i, x = .copy i)}

def wing {I : Type} (f : I → Bool) (b : Bool) : Set (Mark I) :=
  {x | x = .anchor b ∨ ∃ i, x = .copy i ∧ f i = b}

def marker {I : Type} (i : I) : Set (Mark I) := {.copy i, .out i}

def normalFamily {I : Type} (f : I → Bool) : Set (Set (Mark I)) :=
  {A | A = Set.univ ∨ (∃ x, A = {x}) ∨ A = inside ∨
    (∃ b, A = wing f b) ∨ ∃ i, A = marker i}

end RestrictedLCA
