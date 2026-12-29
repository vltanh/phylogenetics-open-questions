module

public import InheritanceMoments.Defs
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-! Continuous genealogies and interior quadrature. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InheritanceMoments

/-- The complete genealogy includes its continuous coalescence times and its
routing choices. Its density depends on p only through these routing factors. -/
def genealogyDensity {G : Type*} (left right : G → ℕ) (coefficient : G → ℝ)
    (p : unitInterval) (g : G) : ℝ :=
  coefficient g * (p : ℝ) ^ left g * (1 - (p : ℝ)) ^ right g

def genealogyLikelihood {G : Type*} [MeasurableSpace G] (ρ : Measure G)
    (left right : G → ℕ) (coefficient : G → ℝ) (p : unitInterval) : ℝ :=
  ∫ g, genealogyDensity left right coefficient p g ∂ρ

/-- Inheritance is averaged outside the usual genealogy integral. -/
def genealogyAverage {G : Type*} [MeasurableSpace G] (μ : Law) (ρ : Measure G)
    (left right : G → ℕ) (coefficient : G → ℝ) : ℝ :=
  ∫ p, genealogyLikelihood ρ left right coefficient p ∂(μ : Measure unitInterval)

def interiorLower (m s : ℝ) : ℝ := (m - s) / (2 * (1 - m))
def interiorUpper (m s : ℝ) : ℝ :=
  m + (s - m ^ 2) / (m - interiorLower m s)
def interiorWeight (m s : ℝ) : ℝ :=
  (m - interiorLower m s) / (interiorUpper m s - interiorLower m s)

/-- Mass w at the upper node y and mass 1-w at the lower node x. -/
def twoNodeLaw (x y w : unitInterval) : Law :=
  ⟨bernoulliMeasure y x w, inferInstance⟩

end InheritanceMoments
