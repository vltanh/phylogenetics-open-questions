module
public import DependentScores.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

def gain (p : ℝ) (x y : Bool) : ℝ :=
  if x then (if y then 1 else 0) else if y then p else 1-p

def rootMass (r q a b c : ℝ) (x y z : Bool) : ℝ :=
  ∑ s : Bool, ∑ i : Bool, gain r false s * gain q s i * gain a i x * gain b i y * gain c s z

def fidelity (k p : ℝ) := 1 - k*p/(k-1)

def contrast (k a b c d q : ℝ) := gap k (fidelity k a) (fidelity k b)
  (fidelity k c) (fidelity k d) (fidelity k q)

def other (k a b c d q : ℝ) := (a-b)*(c-d)*fidelity k q/(k-1)

def rootFirst (p : ℝ) :=
  rootMass 0.1 0.08 p 0.08 p true true false - rootMass 0.1 0.08 p 0.08 p true false true

def rootSecond (p : ℝ) :=
  rootMass 0.1 0.08 p 0.08 p true false true - rootMass 0.1 0.08 p 0.08 p false true true

def switchSign (f g : ℝ → ℝ) :=
  0 < f 0.25 ∧ 0 < g 0.25 ∧ (f 0.05 + f 0.45)/2 < 0 ∧ 0 < (g 0.05 + g 0.45)/2

end DependentScores
