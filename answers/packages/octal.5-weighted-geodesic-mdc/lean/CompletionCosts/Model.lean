module

public import Mathlib

@[expose] public section

namespace CompletionCosts

open scoped BigOperators

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | join : Tree α → Tree α → Tree α

def leafList {α : Type*} : Tree α → List α
  | .leaf a => [a]
  | .join x y => leafList x ++ leafList y

def labels {α : Type*} [DecidableEq α] (T : Tree α) : Finset α :=
  (leafList T).toFinset

def clusters {α : Type*} [DecidableEq α] : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .join x y => insert (labels (.join x y)) (clusters x ∪ clusters y)

def splitSides {α : Type*} [DecidableEq α] (T : Tree α) : Finset (Finset α) :=
  (clusters T).filter (fun C => 2 ≤ C.card ∧ C ≠ labels T)

def restrictClusters {α : Type*} [DecidableEq α] (T : Tree α)
    (R : Finset α) : Finset (Finset α) :=
  ((clusters T).image (fun C => C ∩ R)).erase ∅

def Completes {α : Type*} [DecidableEq α] (S g G : Tree α) : Prop :=
  (leafList G).Nodup ∧ labels G = labels S ∧ restrictClusters G (labels g) = clusters g

noncomputable def eligible {α : Type*} [DecidableEq α] (S g : Tree α) :
    Finset (Finset α) := by
  classical
  exact (splitSides S).filter (fun A => A ∩ labels g = ∅ ∨ A ∩ labels g ∈ clusters g)

noncomputable def lineageCount {α : Type*} [DecidableEq α] (G : Tree α)
    (C : Finset α) : ℕ := by
  classical
  exact ((clusters G).filter (fun A =>
    A ⊆ C ∧ ∀ B ∈ clusters G, A ⊆ B → B ⊆ C → B = A)).card

noncomputable def mdcCost {α : Type*} [DecidableEq α] (S G : Tree α)
    (w : Finset α → ℝ) : ℝ :=
  ∑ C ∈ (clusters S).erase (labels S), w C * ((lineageCount G C : ℝ) - 1)

noncomputable def redistributed {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ E then u i + (∑ j ∈ Finset.univ \ E, u j) / (E.card : ℝ) else 0

end CompletionCosts
