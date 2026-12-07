module

public import Mathlib

@[expose] public section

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

/-- Nontrivial clusters of the retained Figure 8 witness, for the selected
private stem label, payload leaves and two intact private stems. -/
def printedFirst : Finset (Finset (Fin 17)) :=
  {{1, 2}, {3, 4}, {5, 6}, {1, 2, 3, 4, 5, 6}, {0, 1, 2, 3, 4, 5, 6},
    {10, 11}, {9, 10, 11}, {8, 9, 10, 11}, {7, 8, 9, 10, 11},
    {15, 16}, {14, 15, 16}, {13, 14, 15, 16}, {12, 13, 14, 15, 16},
    {7, 8, 9, 10, 11, 12, 13, 14, 15, 16}, Finset.univ}

/-- Nontrivial clusters of the same retained labels in Figure 9. -/
def printedSecond : Finset (Finset (Fin 17)) :=
  {{1, 2}, {3, 4}, {5, 6},
    {10, 11}, {9, 10, 11}, {8, 9, 10, 11}, {7, 8, 9, 10, 11},
    {15, 16}, {14, 15, 16}, {13, 14, 15, 16}, {12, 13, 14, 15, 16}, Finset.univ}

def printedTriples : Fin 3 → Finset (Fin 6) := ![{0, 1, 2}, {0, 3, 4}, {0, 1, 5}]

end BinaryMCS
