import Mathlib

noncomputable section
open MeasureTheory
namespace YuleRecovery

-- x is the nonnegative geometric mean minus one.
def geom (x z : ℝ) : ℝ := z / (1 + x * (1 - z))
def affine (p z : ℝ) : ℝ := 1 - p + p * z
def shock (p : ℝ) (F : ℝ → ℝ) (z : ℝ) : ℝ :=
  F (affine p z) - F (1 - p)
def kernel (s t z : ℝ) : ℝ := geom (Real.exp (s * t) - 1) z
def cohort (g s t z : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..t, g * Real.exp (-(g * a)) * kernel s a z
def original (g s T z : ℝ) : ℝ :=
  Real.exp (-(g * T)) * kernel s T z + cohort g s T z
def raw (F : ℝ → ℝ) (p g s t z : ℝ) : ℝ :=
  shock p F (kernel s t z) +
    (1 - F (1 - p)) * Real.exp (g * t) * cohort g s t z
def recover (F : ℝ → ℝ) (p g s t z : ℝ) : ℝ :=
  raw F p g s t z / ((1 - F (1 - p)) * Real.exp (g * t))

end YuleRecovery
