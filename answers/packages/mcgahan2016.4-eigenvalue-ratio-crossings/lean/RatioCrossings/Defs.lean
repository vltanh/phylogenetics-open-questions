import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open Set Filter
open scoped Topology

namespace RatioCrossings

/-- Increasing to one peak and decreasing thereafter, on the positive half-line. -/
def StrictUnimodal (f : ℝ → ℝ) (p : ℝ) : Prop :=
  0 < p ∧ StrictMonoOn f (Set.Ioc 0 p) ∧ StrictAntiOn f (Set.Ici p)

/-- The source parameters are `r = 1-a`, `s = 1-b`. -/
def Admissible (a b : ℝ) : Prop := 0 < b ∧ b < a ∧ a < 1

/-- Logarithm of the two-rate moment-generating function. -/
def logCoshCurve (a x : ℝ) : ℝ := x + Real.log (Real.cosh (a*x))

/-- Ordinary inverse transport; its inverse and differentiability properties are proved below. -/
def transport (a b x : ℝ) : ℝ :=
  Function.invFun (logCoshCurve b) (logCoshCurve a x)

/-- The moment-generating function in the source, in the parameter a=1-r. -/
def moment (a x : ℝ) : ℝ := Real.exp x * Real.cosh (a*x)

def step (a x : ℝ) : ℝ := a * Real.tanh (a*x)

def speed (a b x : ℝ) : ℝ :=
  (1 + step a x) / (1 + step b (transport a b x))

def curvature (a b x : ℝ) : ℝ :=
  (a^2 - (step a x)^2 -
    (b^2 - (step b (transport a b x))^2) * (speed a b x)^2) /
      (1 + step b (transport a b x))

/-- Elasticity of the inverse transport, away from zero. -/
def elasticity (a b x : ℝ) : ℝ := x * speed a b x / transport a b x

/-- Ratio studied by McGahan. The theorem concerns x>0 and B>1. -/
def ratio (a b B x : ℝ) : ℝ := transport a b x / transport a b (B*x)

def lhs (a b B x : ℝ) : ℝ :=
  transport a b (B*x) * speed a b x /
    (B * transport a b x * speed a b (B*x)) - 1

/-- This is the printed RHS after identifying lowercase b with the scaling parameter B. -/
def rhs (a b B x : ℝ) : ℝ :=
  (1/B-1) * (transport a b (B*x)/transport a b x) *
    (speed a b x/speed a b (B*x)) + B-1

end RatioCrossings
-- END SHARED DEFINITIONS
