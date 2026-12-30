module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-! ### Parent maps -/

variable {I A : Type*} [DecidableEq I]

/-- An inheritance step selects a row indexed by generation and chromosome. -/
def ancestor (x : I → A) : List (A → I) → A → A
  | [], a => a
  | step :: rest, a => ancestor x rest (x (step a))

/-- Rows read on a path at the focal position. -/
def traceRows (x : I → A) : List (A → I) → A → Finset I
  | [], _ => ∅
  | step :: rest, a => insert (step a) (traceRows x rest (x (step a)))

/-- The pair of paths for every possible entrance pair on an interval. -/
def coreRows (x : I → A) (steps : List (A → I)) (E : Finset (A × A)) : Finset I :=
  E.biUnion (fun z => traceRows x steps z.1 ∪ traceRows x steps z.2)

/-- An entrance pair can vary along the chromosome. -/
def entry (s r : List (A → I)) (a b : A) (x : I → A) : A × A :=
  (ancestor x s a, ancestor x r b)

def visited [DecidableEq A] (f : ℕ → A × A) (n : ℕ) : Finset (A × A) :=
  (Finset.range (n+1)).image f

def switches [DecidableEq A] (x y : A × A) : ℝ := if x = y then 0 else 1

/-- A selected parent is always in the preceding carrier class. -/
def carriers (x : I → A) : List (A → I) → Set A → A → Prop
  | [], S, f => ∀ a ∈ S, a = f
  | step :: rest, S, f =>
    ∃ T : Set A, (∀ a ∈ S, x (step a) ∈ T) ∧ carriers x rest T f

/-- Average probability that no focal path used on the interval refreshes. -/
def intact {W : Type*} [Fintype W] (w : W → ℝ) (E : W → Finset (A × A))
    (x : I → A) (steps : List (A → I)) (d : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-d * (coreRows x steps (E i)).card)

/-! ### Pair recursion -/

/-- A stochastic parental row for every chromosome. -/
def rowLaw [Fintype A] (P : A → A → ℝ) : Prop :=
  (∀ a b, 0 ≤ P a b) ∧ ∀ a, ∑ b, P a b = 1

def stayApart [Fintype A] [DecidableEq A] :
    List (A → A → ℝ) → A → A → ℝ
  | [], a, b => if a = b then 0 else 1
  | P :: rest, a, b =>
    if a = b then 0 else
      ∑ u, ∑ v, P a u * P b v * stayApart rest u v

/-- The row is retained with probability t and redrawn uniformly otherwise. -/
def markerRow [Fintype A] [DecidableEq A] (t : ℝ) (x : I → A) (step : A → I)
    (a b : A) : ℝ :=
  (if x (step a) = b then t else 0) + (1-t) / Fintype.card A

def neutralRow (A : Type*) [Fintype A] (_ _ : A) : ℝ := 1 / Fintype.card A

def nonmerge (A : Type*) [Fintype A] : ℝ := 1 - 1 / Fintype.card A

/-- Both sister chromosomes are distinct for J ordinary generations
with probability v^J. Failure at the sweep is accounted for separately. -/
def speciesMatch (v : ℝ) (J : ℕ) (failure : ℝ) : ℝ :=
  1 - (2/3) * v^J * failure

def normalizedGain (p c : ℝ) : ℝ := (c-p) / (1-p)

end SweepTracts
