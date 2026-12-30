module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Zip
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MulticopyScoringDraft

open Finset

/-- Adjacent pairs in one species' depth-first occurrence list. -/
def adjacent {Copy : Type*} (occurrences : List Copy) : List (Copy × Copy) :=
  occurrences.zip occurrences.tail

/-- Net coefficient of the species in a subtree's signed sum. -/
def speciesCoefficient (positive negative : ℕ) : ℤ :=
  (positive : ℤ) - (negative : ℤ)

/-- Intersection count for one color of a candidate species partition. -/
def ColorCount {Species : Type*} [DecidableEq Species]
    (members : Finset Species) (color : Species → Fin 3) (i : Fin 3) : ℕ :=
  (members.filter fun s => color s = i).card

/-- The exterior update on an edge out of a tagged parent. -/
def ExteriorUpdate {Species : Type*} [DecidableEq Species]
    (isSpeciation : Bool) (outside sibling : Finset Species) : Finset Species :=
  if isSpeciation then outside ∪ sibling else outside

/-- The split must pick one color for each of the three sides. -/
def Assignments : Finset (Fin 3 × Fin 3 × Fin 3) :=
  univ.filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)

/-- Equation (1), which counts each quartet class at its designated anchor. -/
def LocalWeight (left right outer : Fin 3 → ℕ) : ℕ :=
  (∑ p ∈ Assignments.filter fun p => p.2.1 < p.2.2,
      (left p.1).choose 2 * right p.2.1 * right p.2.2) +
  ∑ p ∈ Assignments,
    ((left p.1).choose 2 * right p.2.1 +
      (right p.1).choose 2 * left p.2.1) * outer p.2.2

def IsOptimal {Tree : Type*} (allowed : Set Tree) (score : Tree → ℕ) (best : Tree) : Prop :=
  best ∈ allowed ∧ ∀ tree ∈ allowed, score tree ≤ score best

end MulticopyScoringDraft
