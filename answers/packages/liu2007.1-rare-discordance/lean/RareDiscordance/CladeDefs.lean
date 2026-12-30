module

public import RareDiscordance.LawDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {Y X : Type*} [Fintype Y] [Fintype X]

def Hierarchy (C : Finset (Finset Y)) : Prop :=
  Finset.univ ∈ C ∧ (∀ x, {x} ∈ C) ∧ (∀ A ∈ C, A.Nonempty) ∧
  ∀ A ∈ C, ∀ B ∈ C, ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A

def Displays (C : Finset (Finset Y)) (x y z : Y) : Prop :=
  ∃ A ∈ C, x ∈ A ∧ y ∈ A ∧ z ∉ A

def TripleModel (f : Y → Y → Y → X → Fin 3) (u : ℝ)
    (C : Finset (Finset Y)) (p : X → ℝ) : Prop :=
  Hierarchy C ∧ ProbabilityVector p ∧ ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    ∃ i v, (i = 0 ↔ Displays C x y z) ∧ v ≤ u ∧ marginal (f x y z) p = triple i v

end RareDiscordance
