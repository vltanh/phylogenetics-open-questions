module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set
open scoped BigOperators

/-- Actual probability (or finite measure) of a half-open grid cell. -/
def binMass (μ : Measure ℝ) (cut : ℕ → ℝ) (i : ℕ) : ℝ :=
  μ.real (Ioc (cut i) (cut (i + 1)))

/-- Right-endpoint rule for a decreasing kernel. -/
def lowerQuadrature (μ : Measure ℝ) (cut : ℕ → ℝ) (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, binMass μ cut i * f (cut (i + 1))

/-- Left-endpoint rule for a decreasing kernel. -/
def upperQuadrature (μ : Measure ℝ) (cut : ℕ → ℝ) (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, binMass μ cut i * f (cut i)

/-- Largest actual grid-cell mass; zero for the empty grid. -/
def maxBinMass (μ : Measure ℝ) (cut : ℕ → ℝ) (m : ℕ) : ℝ :=
  if h : 0 < m then (Finset.range m).sup' ⟨0, Finset.mem_range.mpr h⟩ (binMass μ cut)
  else 0

end BirthDeathDiversity
