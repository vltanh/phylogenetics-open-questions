import Mathlib

/-! Definitions for the normalized principal-line model on a finite metric spider.
The metric projection and Gaussian reference measure are discussed in the paper.
All expressions below are actual radius-coordinate energies and sample sums. -/

noncomputable section
namespace PrincipalLikelihood

def signedCoordinate {k : ℕ} (j h i : Fin k) (r : ℝ) : ℝ :=
  if i = j then r else if i = h then -r else 0

def residualSq {k : ℕ} (j h i : Fin k) (r : ℝ) : ℝ :=
  if i = j ∨ i = h then 0 else r ^ 2

def pointEnergy {k : ℕ} (lam gam a : ℝ) (j h i : Fin k) (r : ℝ) : ℝ :=
  lam * residualSq j h i r + gam * (signedCoordinate j h i r - a) ^ 2

def firstMoment {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ) (j : Fin k) : ℝ :=
  ∑ t, if I t = j then R t else 0

def secondMoment {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ) (j : Fin k) : ℝ :=
  ∑ t, if I t = j then (R t) ^ 2 else 0

def totalSecond {n : ℕ} (R : Fin n → ℝ) : ℝ := ∑ t, (R t) ^ 2

def sampleEnergy {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a : ℝ) (j h : Fin k) : ℝ :=
  ∑ t, pointEnergy lam gam a j h (I t) (R t)

def reducedLogLikelihood {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a partitionLog : ℝ) (j h : Fin k) : ℝ :=
  -lam * totalSecond R + (lam - gam) * (secondMoment I R j + secondMoment I R h) +
  2 * gam * a * (firstMoment I R j - firstMoment I R h) - (n : ℝ) * partitionLog

/-- The axis-integral constant is A>0, and the total off-axis integral is B>0.
For a k-spider they are sqrt(pi/gamma) and (k-2)*sqrt(pi)/(2*sqrt(lambda)). -/
def axisWeight (A B gam a : ℝ) : ℝ := A / (A + B * Real.exp (-gam * a ^ 2))

def modelPartition (A B gam a : ℝ) : ℝ := A + B * Real.exp (-gam * a ^ 2)

def tiltedPartition (A B gam a : ℝ) : ℝ := A * Real.exp (gam * a ^ 2) + B

def logTiltedPartition (A B gam a : ℝ) : ℝ := Real.log (tiltedPartition A B gam a)

def momentMap (A B gam a : ℝ) : ℝ := a * axisWeight A B gam a

def gaussianCoordVariance (w gam a : ℝ) : ℝ :=
  w / (2 * gam) + a ^ 2 * w * (1 - w)

def locationInformation (w gam a : ℝ) : ℝ :=
  2 * gam * w + 4 * gam ^ 2 * a ^ 2 * w * (1 - w)

/-- A factor gain is its best active log likelihood minus its null log likelihood. -/
def factorGain (active null : ℝ) : ℝ := active - null

end PrincipalLikelihood
end
