module

public import Mathlib

@[expose] public section

noncomputable section

namespace RobustSupertree

/-- An indexed scope list. Equal scopes at different indices remain separate. -/
abbrev Scopes (ι X : Type*) := ι → Finset X

def witnesses {ι X : Type*} [Fintype ι] (scopes : Scopes ι X)
    (part : X → Fin 4) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, ∃ x ∈ scopes i, part x = j)

def translateScopes {ι X Y : Type*} [DecidableEq Y] (scopes : Scopes ι X)
    (project : X → Y) : Scopes ι Y :=
  fun i => (scopes i).image project

def DownwardClosed {ι : Type*} (allowed : Finset ι → Prop) : Prop :=
  ∀ ⦃F G⦄, F ⊆ G → allowed G → allowed F

def UncoveredWitness {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (scopes : Scopes ι X) (allowed : Finset ι → Prop) : Prop :=
  ∀ part : X → Fin 4, Function.Surjective part →
    ∀ F₁ F₂, allowed F₁ → allowed F₂ → ¬ witnesses scopes part ⊆ F₁ ∪ F₂

/-- Per-index restrictions can be compared in a common type, for instance
    by encoding the scope together with the source topology. -/
def disagreements {ι A : Type*} [Fintype ι] [DecidableEq A]
    (v w : ι → A) : Finset ι :=
  Finset.univ.filter fun i => v i ≠ w i

def UniversalUnique {ι A Tree : Type*} [Fintype ι] [DecidableEq A]
    (word : Tree → ι → A) (allowed : Finset ι → Prop) : Prop :=
  ∀ (T U : Tree) (observed : ι → A),
    allowed (disagreements (word T) observed) →
    allowed (disagreements (word U) observed) → T = U

end RobustSupertree

end
