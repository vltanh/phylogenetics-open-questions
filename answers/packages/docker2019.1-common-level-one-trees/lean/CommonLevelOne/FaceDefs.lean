module

public import CommonLevelOne.ClusterDefs

@[expose] public section

namespace CommonLevelOne

variable {α V I : Type} [DecidableEq α]

def Crossing (C D : Finset α) : Prop :=
  ¬ (C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)

/-- A predicate constant across each crossing pair of a switch is constant on its support. -/
def ConnectedChanges (L : Finset α → Atom V) : Prop :=
  ∀ (v : V) (p : Finset α → Prop),
    (∀ C D, (L C).vertex = some v → (L D).vertex = some v →
      Crossing C D → (p C ↔ p D)) →
    ∀ C D, (L C).vertex = some v → (L D).vertex = some v → (p C ↔ p D)

/-- Input networks select their switching assignments independently. -/
def Shared (N₀ : Network α V) (N : I → Network α V) (σ : V → Bool) : Prop :=
  ∀ i, ∃ τ, Tree.Iso (N₀.realize σ) ((N i).realize τ)

def Projection (P : (V → Bool) → Prop) (ρ : V → Bool) : Prop :=
  ∀ v, ∃ σ, P σ ∧ ρ v = σ v

/-- The last side port P and total side labels A bound a bare suffix. -/
def Bare (P A C : Finset α) : Prop :=
  P ⊆ C ∧ C ⊆ A ∧ ¬ C ⊆ P

/-- A suffix with the surviving reticulation child Z. -/
def Joined (P A Z C : Finset α) : Prop :=
  P ∪ Z ⊆ C ∧ C ⊆ A ∪ Z

/-- Clade bounds for a gall with one or both sides occupied. -/
def GallClades (L : Finset α → Atom V) : Prop :=
  ∀ v, (∀ C, (L C).vertex ≠ some v) ∨
    ∃ P A Z : Finset α, P.Nonempty ∧ P ⊆ A ∧ Z.Nonempty ∧ Disjoint A Z ∧
      (L (P ∪ Z)).vertex = some v ∧
      (((L A).vertex = some v ∧
          ∀ C, (L C).vertex = some v → Bare P A C ∨ (Joined P A Z C ∧ ¬ A ⊆ C)) ∨
        ∃ Q B : Finset α, Q.Nonempty ∧ Q ⊆ B ∧ Disjoint A B ∧ Disjoint B Z ∧
          (L (Q ∪ Z)).vertex = some v ∧
          ∀ C, (L C).vertex = some v →
            Bare P A C ∨ Joined P A Z C ∨ Bare Q B C ∨ Joined Q B Z C)

end CommonLevelOne
