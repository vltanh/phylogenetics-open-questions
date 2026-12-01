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

namespace NoisyOrderChallenge

open Finset NoisyOrder

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {J : Type*} [Fintype J]

theorem literal_breaks_eq (C : Edges α) (hC : Valid C) (S : Finset α) :
    literalBreaks C (bitColumn S) = breaks C S := by
  sorry

theorem regular_handshake (A : Edges α) (hA : Valid A) (d : ℕ)
    (hd : ∀ a, degree A a = d) : 2 * A.card = d * Fintype.card α := by
  sorry

theorem circle_card (C : Edges α) (hC : Circular C) : C.card = Fintype.card α := by
  sorry

theorem doubleton_breaks (C : Edges α) (hC : Circular C) (S : Finset α)
    (hS : S.card = 2) : breaks C S = if S ∈ C then 2 else 4 := by
  sorry

theorem shuffle_winners (C : Edges α) (hC : Circular C) (S : Finset α)
    (hS : S.card = 2) :
    (pairPatterns.filter fun T => breaks C S < breaks C T) =
      if S ∈ C then pairPatterns \ C else ∅ := by
  sorry

theorem exact_score (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) :
    exactScore C S = if S ∈ C then adjacencyScore (Fintype.card α) else 0 := by
  sorry

theorem adjacency_score_range (hn : 4 ≤ Fintype.card α) :
    0 < adjacencyScore (Fintype.card α) ∧ adjacencyScore (Fintype.card α) < 1 := by
  sorry

theorem four_fifths_cutoff (hn : 12 ≤ Fintype.card α) :
    (4 / 5 : ℚ) < adjacencyScore (Fintype.card α) := by
  sorry

theorem retention_iff (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    τ ≤ exactScore C S ↔ S ∈ C := by
  sorry

theorem strict_retention_iff (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) (τ : ℚ) (hτ : 0 ≤ τ)
    (hcut : τ < adjacencyScore (Fintype.card α)) :
    τ < exactScore C S ↔ S ∈ C := by
  sorry

theorem retained_eq_inter (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) : retained C A τ = A ∩ C := by
  sorry

theorem retained_bound (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card ≤ Fintype.card α := by
  sorry

theorem retains_n_iff (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card = Fintype.card α ↔ C ⊆ A := by
  sorry

theorem hamiltonian_reduction (hn : 4 ≤ Fintype.card α) (A : Edges α)
    (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    Hamiltonian A ↔ ∃ C, Circular C ∧ (retained C A τ).card = Fintype.card α := by
  sorry

theorem row_ones_eq_degree (A : Edges α) (a : α) : rowOnes A a = degree A a := by
  sorry

theorem cubic_encoding (A : Edges α) (hA : Valid A)
    (hd : ∀ a, degree A a = 3) :
    (∀ a, rowOnes A a = 3) ∧ 2 * A.card = 3 * Fintype.card α := by
  sorry

theorem tsp_identity (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card + tourCost12 C A = 2 * Fintype.card α := by
  sorry

theorem same_optimum_orders (hn : 4 ≤ Fintype.card α) (C D A : Edges α)
    (hC : Circular C) (hD : Circular D) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card ≤ (retained D A τ).card ↔ tourCost12 D A ≤ tourCost12 C A := by
  sorry

theorem weighted_tsp_identity (hn : 4 ≤ Fintype.card α) (C : Edges α)
    (hC : Circular C) (P : J → Finset α) (hP : ∀ j, (P j).card = 2)
    (w : J → ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    weightedRetained C P w τ = weightedTour C P w := by
  sorry

theorem score_tsp_identity (hn : 4 ≤ Fintype.card α) (C : Edges α)
    (hC : Circular C) (P : J → Finset α) (hP : ∀ j, (P j).card = 2)
    (w : J → ℚ) :
    weightedScore C P w = adjacencyScore (Fintype.card α) * weightedTour C P w := by
  sorry

end NoisyOrderChallenge
