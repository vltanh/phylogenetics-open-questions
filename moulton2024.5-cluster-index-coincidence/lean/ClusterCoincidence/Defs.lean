import Mathlib

/-! Definitions from Moulton--Spillner--Wicke (2024), equations (4), (19), (20).
The recursion is on actual maximal proper subclusters. No coefficient equation is assumed.
-/

noncomputable section
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace ClusterCoincidence

variable {α : Type*} [DecidableEq α]

def Valid (F : Finset (Finset α)) : Prop := ∀ C ∈ F, C.Nonempty

def children (F : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  F.filter fun D => D ⊂ C ∧ ¬ ∃ E ∈ F, D ⊂ E ∧ E ⊂ C

def clean (F : Finset (Finset α)) (C : Finset α) : Finset α :=
  C \ (children F C).biUnion id

def arity (F : Finset (Finset α)) (C : Finset α) : ℕ :=
  (children F C).card + (clean F C).card

def indicator (C : Finset α) (x : α) : ℝ := if x ∈ C then 1 else 0

def uniformCoeff (C : Finset α) (x : α) : ℝ := indicator C x / C.card

/-- A single algebraic recurrence equivalent to the three cases in source equation (19).
The attached finset supplies the strict inclusion needed for termination. -/
def esCoeff (F : Finset (Finset α)) (C : Finset α) (x : α) : ℝ :=
  (indicator (clean F C) x +
    ∑ D ∈ (children F C).attach, esCoeff F D.1 x) / arity F C
termination_by C.card
decreasing_by
  exact Finset.card_lt_card (Finset.mem_filter.mp D.property).2.1

/-- Only cardinalities and maximal-child incidence occur in this condition. -/
def LocallyBalanced (F : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ x, indicator (clean F C) x + ∑ D ∈ children F C, uniformCoeff D x =
    (arity F C : ℝ) * uniformCoeff C x

def Balanced (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, LocallyBalanced F C

def CoefficientsEqual (F : Finset (Finset α)) : Prop :=
  ∀ C ∈ F, ∀ x, esCoeff F C x = uniformCoeff C x

def score (F : Finset (Finset α)) (r : Finset α → α → ℝ)
    (w : Finset α → ℝ) (x : α) : ℝ := ∑ C ∈ F, w C * r C x

def FP (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  score F uniformCoeff w x

def ES (F : Finset (Finset α)) (w : Finset α → ℝ) (x : α) : ℝ :=
  score F (esCoeff F) w x

def PositiveWeights (F : Finset (Finset α)) (w : Finset α → ℝ) : Prop :=
  ∀ C ∈ F, 0 < w C

def SameRanking {β : Type*} (p q : β → ℝ) : Prop :=
  ∀ x y, (p x ≤ p y ↔ q x ≤ q y)

def bump (C : Finset α) : Finset α → ℝ := fun D => 1 + if D = C then 1 else 0

def singletonAdjust [Fintype α] (w : Finset α → ℝ) (a : α → ℝ)
    (C : Finset α) : ℝ := w C + ∑ x : α, if C = {x} then a x else 0

def calibration [Fintype α] (p d : α → ℝ) (x : α) : ℝ :=
  1 + (∑ y : α, |p y + d y / 2|) - p x - d x / 2

def cancellationFamily : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}, {0, 3},
   {0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 3}}

def cancellationRowQ (C : Finset (Fin 4)) (x : Fin 4) : ℚ :=
  if C = {0, 1, 2} then ![1/4, 1/2, 1/4, 0] x else
  if C = {1, 2, 3} then ![0, 1/4, 1/2, 1/4] x else
  if C = {0, 2, 3} then ![1/4, 0, 1/4, 1/2] x else
  if C = {0, 1, 3} then ![1/2, 1/4, 0, 1/4] x else
    (if x ∈ C then 1 else 0) / C.card

def cancellationRow (C : Finset (Fin 4)) (x : Fin 4) : ℝ :=
  cancellationRowQ C x

end ClusterCoincidence
-- END SHARED DEFINITIONS
