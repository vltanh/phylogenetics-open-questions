import Mathlib

/-!
Finite multinomial likelihood, with its zero-support convention made explicit.
`Score` is used only when `FiniteAt` holds.  A competitor violating `FiniteAt`
has extended log likelihood minus infinity, not the real-valued `log 0` score.
-/
namespace MLRegions
open scoped BigOperators
noncomputable section

universe u
variable {ι : Type u} [Fintype ι]

abbrev Vector (ι : Type u) := ι → ℝ

def Probability (p : Vector ι) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def simplex : Set (Vector ι) := {p | Probability p}

def FiniteAt (p q : Vector ι) : Prop := ∀ i, 0 < p i → 0 < q i

def Score (p q : Vector ι) : ℝ := ∑ i, p i * Real.log (q i)

def Gap (p q r : Vector ι) : ℝ := Score p q - Score p r

def mix (p q : Vector ι) (t : ℝ) : Vector ι :=
  fun i => (1 - t) * p i + t * q i

def ValidModel (M : Set (Vector ι)) : Prop := ∀ q ∈ M, Probability q

def Optimal (M : Set (Vector ι)) (p q : Vector ι) : Prop :=
  Probability p ∧ q ∈ M ∧ FiniteAt p q ∧
    ∀ r ∈ M, FiniteAt p r → Score p r ≤ Score p q

def StrictOptimal (M : Set (Vector ι)) (p q : Vector ι) : Prop :=
  Optimal M p q ∧
    ∀ r ∈ M, r ≠ q → FiniteAt p r → Score p r < Score p q

/-- All datasets with at least one finite maximizing distribution in A. -/
def Region (M A : Set (Vector ι)) : Set (Vector ι) :=
  {p | ∃ q ∈ A, Optimal M p q}

/-- B is the union of competing topology models. -/
def SeparatedRegion (M A B : Set (Vector ι)) : Set (Vector ι) :=
  {p | ∃ q ∈ A, Optimal M p q ∧
    ∀ r ∈ B, FiniteAt p r → Score p r < Score p q}

/-- An arbitrary global-MLE selector, not assumed continuous. -/
def SelectedRegion (A : Set (Vector ι)) (select : Vector ι → Vector ι) :
    Set (Vector ι) := {p | Probability p ∧ select p ∈ A}

/-- Literal three-stage connecting path: data, fitted model path, data. -/
def Incidence (M A : Set (Vector ι)) : Set (Vector ι × Vector ι) :=
  {z | z.2 ∈ A ∧ Optimal M z.1 z.2}

def slide (t : ℝ) (z : Vector ι × Vector ι) : Vector ι × Vector ι :=
  (mix z.1 z.2 t, z.2)

end
end MLRegions
