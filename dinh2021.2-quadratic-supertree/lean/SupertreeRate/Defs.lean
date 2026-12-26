import Mathlib

/-!
Canonical definitions for the source-reviewed draft. No proof is contained here.
`hellKernel` uses the squared Hellinger convention without a factor of one half.
-/

noncomputable section
open MeasureTheory

namespace SupertreeRate

def klKernel (z : ℝ) : ℝ := Real.exp z - 1 - z

def hellKernel (z : ℝ) : ℝ := (Real.exp (z / 2) - 1) ^ 2

def density (A beta r : ℝ) : ℝ := A * Real.exp (-beta * r)

def logRatio (b beta d0 d1 : ℝ) : ℝ := b - beta * (d1 - d0)

abbrev Chart (d : ℕ) := EuclideanSpace ℝ (Fin d)

def positiveCap {d : ℕ} (a : ℝ) (u : Chart d) : Set (Chart d) :=
  Metric.closedBall ((4 * a) • u) a

def negativeCap {d : ℕ} (a : ℝ) (u : Chart d) : Set (Chart d) :=
  Metric.closedBall ((-4 * a) • u) a

def patch {d : ℕ} (a : ℝ) : Set (Chart d) :=
  Metric.closedBall (0 : Chart d) (6 * a)

def capVolume (d : ℕ) (a : ℝ) : ℝ :=
  (volume : Measure (Chart d)).real (Metric.closedBall 0 a)

def hellIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) : ℝ :=
  ∫ x, p x * hellKernel (z x) ∂μ

def klIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p z : Ω → ℝ) : ℝ :=
  ∫ x, p x * klKernel (z x) ∂μ

def localCoefficient (d : ℕ) (a A beta : ℝ) : ℝ :=
  capVolume d a * A * Real.exp (-5 * beta * a) * beta ^ 2 / 144

def likelihoodNetBound (N L eta information r : ℝ) : ℝ :=
  N * Real.exp ((L + eta - information * r ^ 2) / 2)

end SupertreeRate
