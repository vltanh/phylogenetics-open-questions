module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped Topology BigOperators Matrix MatrixOrder

namespace GaussianBoundary

def scalarGap (x : ℝ) : ℝ := x - 1 - Real.log x

def steinGap {I : Type*} [finiteI : Fintype I] [decI : DecidableEq I]
    (A : Matrix I I ℝ) : ℝ :=
  A.trace - Fintype.card I - Real.log A.det

def quadratic {I : Type*} [finiteI : Fintype I]
    (A : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  v ⬝ᵥ (A *ᵥ v)

/-- Twice the normalized negative Gaussian log likelihood, omitting its fixed constant.
S is the centred empirical covariance and m is the empirical mean. -/
def gaussianLoss {I : Type*} [finiteI : Fintype I] [decI : DecidableEq I]
    (S : Matrix I I ℝ) (m : I → ℝ) (C : Matrix I I ℝ) (u : I → ℝ) : ℝ :=
  Real.log C.det + (S * C⁻¹).trace + quadratic C⁻¹ (m - u)

def gaussianExcess {I : Type*} [finiteI : Fintype I] [decI : DecidableEq I]
    (S : Matrix I I ℝ) (m : I → ℝ) (C : Matrix I I ℝ) (u : I → ℝ) : ℝ :=
  gaussianLoss S m C u - (Real.log S.det + Fintype.card I)

def whitenedPrecision {I : Type*} [finiteI : Fintype I] [decI : DecidableEq I]
    (S C : Matrix I I ℝ) : Matrix I I ℝ :=
  CFC.sqrt S * C⁻¹ * CFC.sqrt S

def spectralRadiusBound (d : ℝ) : ℝ := Real.sqrt d * (2 + Real.sqrt d)

/-- The Brownian covariance induced by nonnegative variances on fixed clades.
No lower determinant or edge bound occurs in this definition. -/
def cladeCovariance {I E : Type*} [finiteE : Fintype E]
    (clade : E → I → ℝ) (weight : E → ℝ) : Matrix I I ℝ :=
  fun i j => ∑ e, weight e * clade e i * clade e j

def nonnegativeWeights {E : Type*} (weight : E → ℝ) : Prop :=
  ∀ e, 0 ≤ weight e

/-- Root-augmented pairwise distance: `none` is the ancestral taxon. -/
def augmentedDistance {I : Type*} (C : Matrix I I ℝ) : Option I → Option I → ℝ
  | none, none => 0
  | none, some i => C i i
  | some i, none => C i i
  | some i, some j => C i i + C j j - 2 * C i j

end GaussianBoundary
-- END SHARED DEFINITIONS
