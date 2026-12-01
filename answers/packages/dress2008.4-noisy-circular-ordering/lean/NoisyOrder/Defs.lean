module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace NoisyOrder

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A simple graph is stored as a finite family of unordered two-element sets. -/
abbrev Edges (α : Type*) := Finset (Finset α)

def Valid (E : Edges α) : Prop := ∀ e ∈ E, e.card = 2

def incidence (E : Edges α) (a : α) : Edges α := E.filter (a ∈ ·)

def degree (E : Edges α) (a : α) : ℕ := (incidence E a).card

/-- The binary alignment column with state 1 exactly on `S`. -/
def bitColumn (S : Finset α) (a : α) : Bool := decide (a ∈ S)

/-- The number of state changes along the unordered consecutive pairs. -/
def literalBreaks (C : Edges α) (f : α → Bool) : ℕ :=
  (C.filter fun e => ∃ a ∈ e, ∃ b ∈ e, f a ≠ f b).card

def cutEdges (C : Edges α) (S : Finset α) : Edges α :=
  C.filter fun e => (e ∩ S).card = 1

def breaks (C : Edges α) (S : Finset α) : ℕ := (cutEdges C S).card

/-- A circular taxon order represented by its consecutive unordered pairs.
Connectedness is the ordinary nontrivial-cut condition. -/
structure Circular (C : Edges α) : Prop where
  valid : Valid C
  regular : ∀ a, degree C a = 2
  connected : ∀ S : Finset α, S.Nonempty → S ≠ univ → (cutEdges C S).Nonempty

/-- All possible placements of the two 1s of a shuffled binary doubleton. -/
def pairPatterns : Finset (Finset α) := (univ : Finset α).powersetCard 2

/-- The exact population score: strict upper tail of the shuffle distribution. -/
def exactScore (C : Edges α) (S : Finset α) : ℚ :=
  ((pairPatterns.filter fun T => breaks C S < breaks C T).card : ℚ) /
    ((pairPatterns (α := α)).card : ℚ)

def adjacencyScore (n : ℕ) : ℚ := ((n : ℚ) - 3) / ((n : ℚ) - 1)

/-- The program's convention retains equality at the cutoff. -/
def retained (C A : Edges α) (τ : ℚ) : Edges α :=
  A.filter fun S => τ ≤ exactScore C S

def rowOnes (A : Edges α) (a : α) : ℕ :=
  (A.filter fun S => bitColumn S a = true).card

/-- The standard spanning connected degree-two-subgraph definition. -/
def Hamiltonian (A : Edges α) : Prop := ∃ C, Circular C ∧ C ⊆ A

def tourCost12 (C A : Edges α) : ℕ := ∑ e ∈ C, if e ∈ A then 1 else 2

variable {J : Type*} [Fintype J]

/-- Indexed sites permit repetitions and distinct weights. -/
def weightedRetained (C : Edges α) (P : J → Finset α) (w : J → ℚ) (τ : ℚ) : ℚ :=
  ∑ j, if τ ≤ exactScore C (P j) then w j else 0

def edgeWeight (P : J → Finset α) (w : J → ℚ) (e : Finset α) : ℚ :=
  ∑ j, if P j = e then w j else 0

def weightedTour (C : Edges α) (P : J → Finset α) (w : J → ℚ) : ℚ :=
  ∑ e ∈ C, edgeWeight P w e

def weightedScore (C : Edges α) (P : J → Finset α) (w : J → ℚ) : ℚ :=
  ∑ j, w j * exactScore C (P j)

end NoisyOrder
-- END SHARED DEFINITIONS
