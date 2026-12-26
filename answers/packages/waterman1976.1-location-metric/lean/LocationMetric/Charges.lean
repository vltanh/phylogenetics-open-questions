module
public import LocationMetric.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]


def staged (d : Prices α) (f : Spacing) : Spacing → ℕ → List (Column α) → ℝ≥0
  | _, _, [] => 0
  | s, r, (a,b) :: A =>
    if a = b then staged d f s (r+1) A
    else d a b + s r + staged d f f 0 A

def chargedDistance (d : Prices α) (f s : Spacing) (x y : List α) : ℝ≥0∞ :=
  sInf {w | ∃ A, IsAlignment x y A ∧ w = (staged d f s 0 A : ℝ≥0∞)}

def continued (s : Spacing) : Spacing := fun k => if k = 0 then 0 else s k

def token (c : ℝ≥0) (a : Option α) : ℝ≥0 := if a.isSome then c else 0

def letterPrice (c : ℝ≥0) (a b : Option α) : ℝ≥0 :=
  if a = b then 0 else token c a + token c b

def blockDistance (c : ℝ≥0) (s : Spacing) (x y : List α) : ℝ≥0∞ :=
  chargedDistance (letterPrice c) (continued s) s x y

def Safe (d : Prices α) (f s : Spacing) : Prop :=
  (s = f ∧ ShiftedSubadditive f) ∨ UniformIndels d

end LocationMetric
