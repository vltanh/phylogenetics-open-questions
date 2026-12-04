import Mathlib

namespace BinaryMCS

variable {L : Type*} [DecidableEq L]

/-- Internal rooted clusters on restricting to the labels in X. -/
def rootedCompatible (first second : Finset (Finset L)) (X : Finset L) : Prop :=
  ∀ A ∈ first, ∀ B ∈ second,
    Disjoint (A ∩ X) (B ∩ X) ∨ A ∩ X ⊆ B ∩ X ∨ B ∩ X ⊆ A ∩ X

/-- Each cluster represents the indicated side of a split on X. -/
def splitCompatible (first second : Finset (Finset L)) (X : Finset L) : Prop :=
  ∀ A ∈ first, ∀ B ∈ second,
    Disjoint (A ∩ X) (B ∩ X) ∨ A ∩ X ⊆ B ∩ X ∨ B ∩ X ⊆ A ∩ X ∨ X ⊆ A ∪ B

def payloadSize (q : ℕ) : ℕ := q + 2

def privateSize (q : ℕ) : ℕ := 2 * payloadSize q + 2

def threshold (setCount q : ℕ) : ℕ :=
  setCount * privateSize q + q * (payloadSize q - 2)

end BinaryMCS
