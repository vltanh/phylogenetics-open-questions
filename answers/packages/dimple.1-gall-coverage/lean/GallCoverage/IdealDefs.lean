module

public import GallCoverage.Model
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

variable {X W N G R : Type*}

/-- Distinct worlds may have the same topology and different numerical parameters. -/
def identifies (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) : Prop :=
  ∀ a b, aux a = aux b → (∀ Y ∈ family, record a Y = record b Y) → top a = top b

def hereditary (record : W → Finset X → R) : Prop :=
  ∀ a b A Y, A ⊆ Y → record a Y = record b Y → record a A = record b A

def witness (record : W → Finset X → R) (a b : W) (A : Finset X) : Prop :=
  record a A ≠ record b A ∧ ∀ B ⊂ A, record a B = record b B

def maxWitness (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (d : ℕ) : Prop :=
  ∀ a b, aux a = aux b → top a ≠ top b →
    ∃ A ⊆ taxa, A.card ≤ d ∧ record a A ≠ record b A

def covers (taxa : Finset X) (family : Finset (Finset X)) (d : ℕ) : Prop :=
  ∀ A ⊆ taxa, A.card = d → ∃ Y ∈ family, A ⊆ Y

variable {I : Type*} [DecidableEq X]

def feasible (pool : Finset I) (weight : I → ℕ) (s : ℕ) : Finset (Finset I) :=
  pool.powerset.filter (fun B => ∑ i ∈ B, weight i ≤ s)

def menu (pool : Finset I) (weight : I → ℕ) (label : I → Finset X) (s : ℕ) :
    Finset (Finset X) :=
  (feasible pool weight s).image (fun B => B.biUnion label)

noncomputable def firstOrder [DecidableEq I] (pool B : Finset I) := B.toList ++ (pool \ B).toList

def firstBin (weight : I → ℕ) (room : ℕ) : List I → List I
  | [] => []
  | i :: rest =>
    if weight i ≤ room then i :: firstBin weight (room-weight i) rest
    else firstBin weight room rest

end GallCoverageDraft
