module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace PrecedenceIdeals

def IsIdeal {A : Type} [Preorder A] (s I : Finset A) : Prop :=
  I ⊆ s ∧ ∀ ⦃a b⦄, a ∈ s → b ∈ I → a ≤ b → a ∈ I

abbrev Ideal {A : Type} [Preorder A] (s : Finset A) := {I : Finset A // IsIdeal s I}

def upper {A : Type} [Preorder A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (s : Finset A) (x : A) : Finset A := s.filter (fun y => x ≤ y)

def lower {A : Type} [Preorder A] [DecidableRel ((· ≤ ·) : A → A → Prop)]
    (s : Finset A) (x : A) : Finset A := s.filter (fun y => y ≤ x)

end PrecedenceIdeals
