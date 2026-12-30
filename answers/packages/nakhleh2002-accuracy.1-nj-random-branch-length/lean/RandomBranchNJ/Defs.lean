import Mathlib

noncomputable section

namespace RandomBranchNJ

/-- The Gamma Laplace transform applied to a K2P spectral rate. -/
def gammaMode (shape rate distance : ℝ) : ℝ :=
  Real.rpow (1 + rate * distance / shape) (-shape)

/-- The two empirical K2P spectral modes get coefficients one half and one quarter. -/
def gammaCorrection (shape mode₁ mode₂ : ℝ) : ℝ :=
  shape / 2 * (Real.rpow mode₁ (-1 / shape) - 1) +
    shape / 4 * (Real.rpow mode₂ (-1 / shape) - 1)

def parentProbability (n child parent : ℕ) : ℚ :=
  2 * ((n - parent : ℕ) : ℚ) /
    (((n - child : ℕ) : ℚ) * ((n - child - 1 : ℕ) : ℚ))

def fixedAgeBound (n : ℕ) (h : ℝ) : ℝ :=
  n * h * (3 + 2 * Real.log (1 / (2 * h)))

def scaledWaitingBound (n : ℕ) (s H ξ : ℝ) : ℝ :=
  ((n - 2 : ℕ) : ℝ) *
    (ξ + 1 - Real.exp (-(2 * s / H) * Real.log ((n : ℝ) / ξ)))

def classSize {X S : Type*} [Fintype X] (row : X → S) (s : S) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => row x = s)).card

end RandomBranchNJ

end
