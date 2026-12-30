module

public import SweepTracts.TreeDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def spaces (s : List (A → I)) : Finset I :=
  s.toFinset.biUnion rowSet

def matrices (w : I → A → ℝ) (s : List (A → I)) : List (A → A → ℝ) :=
  s.map (fun j a b => w (j a) b)

/-- Condition on the parental choices for the selected generations. -/
def pin (w : I → A → ℝ) (U : Finset I) (x : I → A) (i : I) (a : A) : ℝ :=
  if i ∈ U then if x i = a then 1 else 0 else w i a

def blend (w ν : I → A → ℝ) (t : ℝ) (i : I) (a : A) : ℝ :=
  t * ν i a + (1-t) * w i a

def crossing (w : I → A → ℝ) (s : List (A → I)) (x : I → A) (t : ℝ) : I → A → ℝ :=
  blend w (pin w (spaces s) x) t

/-- The parental maps during the sweep can have any joint law supported on a single founder. -/
def founding (s : List (A → I)) (μ : (I → A) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ ∀ x, μ x ≠ 0 → ∃ f, carriers x s Set.univ f

def sweepLaw (w : I → A → ℝ) (s : List (A → I)) (μ : (I → A) → ℝ) (y : I → A) : ℝ :=
  ∑ x, μ x * productLaw (pin w (spaces s) x) y

def paths (l l' : List (A → I)) (a b : A) (c : (I → A) → A) (x : I → A) : A × A × A :=
  (ancestor x l a, ancestor x l' b, c x)

end SweepTracts
