import Mathlib

/-!
Definitions for the deterministic certificates in the accompanying paper.
These are copied literally, apart from the namespace, into the independent
Palomar Challenge and Solution. No convergence assertion is hidden in a definition.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace GTRScore

-- BEGIN SHARED DEFINITIONS
def resetMass (lambda pi t u0 : ℝ) : ℝ :=
  pi * (1 - Real.exp (-lambda * t)) + Real.exp (-lambda * t) * u0

def resetSlope {ι : Type*} (s : Finset ι) (lambda t u0 : ℝ)
    (q u : ι → ℝ) : ℝ :=
  Real.exp (-lambda * t) * ∑ k ∈ s, q k * (u k - u0)

def productSlope {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, d i * ∏ j ∈ s.erase i, p j

def mixtureMass {ι : Type*} (s : Finset ι) (c p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, c i * p i

def mixtureSlope {ι : Type*} (s : Finset ι) (c d : ι → ℝ) : ℝ :=
  ∑ i ∈ s, c i * d i

def radialScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g : E) : ℝ := ⟪w, g⟫ / ‖w‖

def contourScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g : E) : ℝ := ⟪w, g⟫ / (‖w‖ * ‖g‖)

def moveFactor (u : ℝ) : ℝ :=
  Real.exp (-|u| / 2) + 1 - min 1 (Real.exp u)
-- END SHARED DEFINITIONS

end GTRScore
