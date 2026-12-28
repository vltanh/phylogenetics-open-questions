module
public import HomologyChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {X I : Type} [Fintype I]

def indicator (D : X → Prop) (x : X) : ℝ := if D x then 1 else 0

def rank (t : I → ℝ) (i : I) :=
  (univ.filter (fun j => t i ≤ t j)).card

def rounded (x : ℝ) (i : ℕ) := |10^6*x-(i:ℝ)| < 1/2

def chord (b x y z w : ℝ) :=
  if x < z then ((z-b)*y+(b-x)*w)/(z-x) else y

end HomologyChoice
