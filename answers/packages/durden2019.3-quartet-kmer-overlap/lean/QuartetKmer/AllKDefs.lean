import QuartetKmer.Defs

/-! Theorem-free definitions for an arbitrary fixed word length. The index j
in the finite sums represents the source paper's index j+1. -/

noncomputable section
open scoped BigOperators
namespace QuartetKmer

def merCoefficient (k j : ℕ) : ℝ := (k.choose (j+1) : ℝ) * 3^(j+1)

def merSignal (k : ℕ) (s x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, merCoefficient k j * x^(j+1) / (1 + (j+1 : ℝ)*s)

def merChart12 (k : ℕ) (p : E) : E := fun i => merSignal k (p 5) (path12 p i)
def merChart14 (k : ℕ) (p : E) : E := fun i => merSignal k (p 5) (path14 p i)

def merNormalizedDistance (k : ℕ) (z : E) : E :=
  fun i => ((4 : ℝ)^k - 1 - z i) / (4 : ℝ)^k

def starAt (e : ℝ) : E := ![e, 2*e, 3*e, 4*e, 0, 1]
def starProducts (e : ℝ) : E := ![2*e^2, 3*e^2, 4*e^2, 6*e^2, 8*e^2, 12*e^2]

/-- The x derivative of the signal at population coordinate s=1. -/
def slopeX (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (merCoefficient k j * (j+1 : ℝ) / (j+2 : ℝ)) * x^j

/-- The s derivative at s=1 after cancelling its common factor x. -/
def slopeS (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (-(merCoefficient k j * (j+1 : ℝ)) / (j+2 : ℝ)^2) * x^j

/-- Removable extension at x=0 of (partial_s F)/(x partial_x F). -/
def populationRatio (k : ℕ) (x : ℝ) : ℝ := slopeS k x / slopeX k x

def populationVector (k : ℕ) (e : ℝ) : E :=
  fun i => populationRatio k (starProducts e i)

def quotientA (y : E) : ℝ := y 0 + y 5 - y 1 - y 4
def quotientB (y : E) : ℝ := y 0 + y 5 - y 2 - y 3

def normalMatrix12 (w : E) : Mat :=
  ![![1,1,0,0,0,w 0], ![1,0,1,0,-1,w 1], ![1,0,0,1,-1,w 2],
    ![0,1,1,0,-1,w 3], ![0,1,0,1,-1,w 4], ![0,0,1,1,0,w 5]]

def normalMatrix14 (w : E) : Mat :=
  ![![1,1,0,0,-1,w 0], ![1,0,1,0,-1,w 1], ![1,0,0,1,0,w 2],
    ![0,1,1,0,0,w 3], ![0,1,0,1,-1,w 4], ![0,0,1,1,-1,w 5]]

def normal12 (w : E) : E →ₗ[ℝ] E := Matrix.toLin' (normalMatrix12 w)
def normal14 (w : E) : E →ₗ[ℝ] E := Matrix.toLin' (normalMatrix14 w)

def normalInward : E := ![0,-1,-1,-1,-1,0]

/-- Conversion from fidelity-coordinate tangents to relative pendant tangents. -/
def relativeScale (e : ℝ) : E →ₗ[ℝ] E :=
  Matrix.toLin' (Matrix.diagonal ![e⁻¹, (2*e)⁻¹, (3*e)⁻¹, (4*e)⁻¹, 1, 1])

/-- Positive row scaling in the observation Jacobian. -/
def observationScale (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  Matrix.toLin' (Matrix.diagonal (fun i =>
    starProducts e i * slopeX k (starProducts e i)))

def merJacobian12 (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  (observationScale k e).comp ((normal12 (populationVector k e)).comp (relativeScale e))

def merJacobian14 (k : ℕ) (e : ℝ) : E →ₗ[ℝ] E :=
  (observationScale k e).comp ((normal14 (populationVector k e)).comp (relativeScale e))

end QuartetKmer
