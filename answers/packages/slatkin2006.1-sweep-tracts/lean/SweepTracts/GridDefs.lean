module

public import SweepTracts.PedigreeDefs
public import SweepTracts.ThresholdDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [DecidableEq I] [DecidableEq A]

/-- The rows used by ancestors before reaching the sweep do not overlap its rows. -/
def separate (s r t : List (A → I)) : Prop :=
  ∀ j ∈ t, ∀ i ∈ s ++ r, ∀ a b, j a ≠ i b

/-- Both entrances meet during the sweep for every pair in E. -/
def covered (x : I → A) (s : List (A → I)) (E : Finset (A × A)) : Prop :=
  ∀ z ∈ E, ancestor x s z.1 = ancestor x s z.2

/-- The topology is concordant if the entering sister lineages coalesce in s. -/
def conclusive (C : (I → A) → Bool) (r t s : List (A → I)) (a b : A) : Prop :=
  ∀ x, ancestor x s (ancestor x r a) = ancestor x s (ancestor x t b) → C x = true

/-- A sufficient event for the markers in E to share a parental path. -/
def hold (x : I → A) (s : List (A → I)) (d : ℝ) (E : Finset (A × A)) : ℝ := by
  classical
  exact if covered x s E then Real.exp (-d * (coreRows x s E).card) else 0

variable [Fintype I] [Fintype A]

/-- Distribution of the set of entrance pairs seen on a regular grid. -/
def visits (w : I → A → ℝ) (r t : List (A → I)) (a b : A) (δ : ℝ) :
    ℕ → (I → A) → Finset (A × A) → ℝ
  | 0, x, E => if {entry r t a b x} = E then 1 else 0
  | n+1, x, E => future w (fun y =>
      ∑ F, visits w r t a b δ n y F * if insert (entry r t a b x) F = E then 1 else 0) δ x

/-- Probability of agreement across the grid from the given central state. -/
def grid (w : I → A → ℝ) (C : (I → A) → Bool) (δ : ℝ) :
    ℕ → (I → A) → ℝ
  | 0, x => score C x
  | n+1, x => score C x * future w (grid w C δ n) δ x

end SweepTracts
