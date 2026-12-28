module
public import LevelTwoWern.Defs
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation
open scoped Classical

/-- The no-gain probabilities on genetic arcs are fixed across histories. -/
def IrreversibleParams (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ) : Prop :=
  (∀ h, 0 < t h) ∧ (∑ h, t h) = 1 ∧ ∀ e ∈ N.genetic, 0 < s e ∧ s e < 1

def geneticPath (N : Network) (h : TwoSwitches) (x : ℕ) : Finset Arc :=
  N.genetic.filter fun e => Switch N (basicHistory h) e.1 e.2 ∧
    ReflTransGen (Switch N (basicHistory h)) e.2 x

/-- All leaves in C retain zero exactly when every genetic arc to them avoids a gain. -/
def absence (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ) (C : Finset ℕ) : ℝ :=
  ∑ h, t h * ∏ e ∈ C.biUnion (geneticPath N h), s e

def zeroCov (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ) (x y : ℕ) : ℝ :=
  absence N t s {x,y} - absence N t s {x} * absence N t s {y}

def absenceDet (N : Network) (t : TwoSwitches → ℝ) (s : Arc → ℝ) : ℝ :=
  zeroCov N t s 3 1 * zeroCov N t s 0 5 - zeroCov N t s 3 5 * zeroCov N t s 0 1

end LevelTwoWern
