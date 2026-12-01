module
public import Mathlib
@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace YuleRates
open Filter Set

def singletonFlow (r s d : ℝ) : ℝ := (1-r)*s + r*d - 2*s*d - s^2
def biasFlow (r x e : ℝ) : ℝ := (e-2*r)*x
def tieFlow (x e : ℝ) : ℝ := (1-4*e+3*e^2-x^2)/2
def accuracy (x : ℝ) : ℝ := (1+x)/2
def base (r : ℝ) : ℝ := Real.sqrt ((1-2*r)*(1-6*r))
def damping (r : ℝ) : ℝ := 2-6*r
def slow (r : ℝ) : ℝ :=
  (damping r - Real.sqrt ((damping r)^2-4*(base r)^2))/2
def delta (r : ℝ) : ℝ := 2*r-1/3

/-- The ODE of the one-lineage-start model, in birth-rate time units.
The probability conditions amount to nonnegativity of S, D and E. -/
structure Trajectory (r : ℝ) (x e : ℝ → ℝ) : Prop where
  x0 : x 0 = 1
  e0 : e 0 = 0
  probabilities : ∀ u ≥ 0, 0 ≤ e u ∧ |x u| + e u ≤ 1
  dx : ∀ u ≥ 0, HasDerivAt x (biasFlow r (x u) (e u)) u
  de : ∀ u ≥ 0, HasDerivAt e (tieFlow (x u) (e u)) u

def converges (f : ℝ → ℝ) (c : ℝ) := Tendsto f atTop (nhds c)

end YuleRates
-- END SHARED DEFINITIONS
