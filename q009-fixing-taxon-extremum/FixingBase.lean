module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace FixingExtremum

variable {α : Type*} [DecidableEq α]

/-- A missing family closed against isolated facets of a simplex. -/
def Stable (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ F ∈ D, ∀ y ∈ U, y ∉ F → ∃ x ∈ F, insert y (F.erase x) ∈ D

def Uniform (k : ℕ) (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ F ∈ D, F ⊆ U ∧ F.card = k

def IsPartition (k : ℕ) (U : Finset α) (P : Finset (Finset α)) : Prop :=
  P.card = k ∧ (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, B ⊆ U) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ x ∈ U, ∃ B ∈ P, x ∈ B)

def Transversal (P : Finset (Finset α)) (F : Finset α) : Prop :=
  (∀ B ∈ P, (F ∩ B).card = 1) ∧ (∀ x ∈ F, ∃ B ∈ P, x ∈ B)

def NoCut (k : ℕ) (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ∀ P, IsPartition k U P → ∃ F, Transversal P F ∧ F ∉ D

def profile (U A : Finset α) (D : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (U \ A).powerset.filter (fun t => insert x t ∈ D)

end FixingExtremum
