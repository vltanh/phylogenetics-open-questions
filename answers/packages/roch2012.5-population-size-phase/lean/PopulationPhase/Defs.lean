import Mathlib

noncomputable section

namespace PopulationPhase

/-- Dimensionless root time is `x = b t`; population-rate ratio is `θ = a / b`. -/
def survival (θ x : ℝ) : ℝ := Real.exp (-θ * x)

/-- Continuous divided exponential, including the removable value at `z = θ`. -/
def dividedExp (θ x z : ℝ) : ℝ :=
  if z = θ then x * survival θ x
  else (Real.exp (-z * x) - survival θ x) / (θ - z)

/-- Contribution after all three lineages enter the ancestral root population. -/
def rootCoefficient (z : ℝ) : ℝ :=
  (1 + 1 / (1 + z) + 1 / (1 - z)) / 3

/-- Exact moment generating function of `b(T_AB - T_AC)`. -/
def mgf (θ x z : ℝ) : ℝ :=
  θ / (1 + z) * dividedExp θ x z + survival θ x * rootCoefficient z

/-- Known three-category plurality Chernoff coefficient. -/
def plurality (q : ℝ) : ℝ :=
  q / 3 + 2 * Real.sqrt ((q / 3) * (1 - 2 * q / 3))

/-- Open tilting interval; the MGF is finite exactly for `-1 < z < 1`. -/
def Tilt (z : ℝ) : Prop := 0 < z ∧ z < 1

def steacCoefficient (θ x : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ z : ℝ, Tilt z ∧ y = mgf θ x z}

def steacExponent (θ x : ℝ) : ℝ := -Real.log (steacCoefficient θ x)
def pluralityExponent (θ x : ℝ) : ℝ := -Real.log (plurality (survival θ x))

def lowTilt (θ : ℝ) : ℝ := 2 * θ / (θ + 2)
def lowA (θ : ℝ) : ℝ :=
  θ / ((1 + lowTilt θ) * (θ - lowTilt θ))
def lowB (θ : ℝ) : ℝ := rootCoefficient (lowTilt θ)
def lowGap (θ : ℝ) : ℝ := lowTilt θ - θ / 2

/-- Explicit sufficient horizon when the root is less than twice as large. -/
def lowHorizon (θ : ℝ) : ℝ :=
  max 1 (max (Real.log (6 * lowA θ) / lowGap θ)
    (Real.log (6 * lowB θ) / (θ / 2)))

def highHorizon (θ : ℝ) : ℝ :=
  max 1 (Real.log 16 / (θ / 2 - 1))

def boundaryTilt (x : ℝ) : ℝ := 1 - 1 / (64 * x)

end PopulationPhase
