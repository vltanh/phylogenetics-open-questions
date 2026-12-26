module

public import Mathlib

open scoped Classical

@[expose] public section

open scoped BigOperators

noncomputable section
namespace InversionMoments

def angle (n k : ℕ) : ℝ := 2 * Real.pi * k / n

def phase (theta : ℝ) (p : ℕ) : ℂ :=
  Complex.exp (((theta * p : ℝ) : ℂ) * Complex.I)

def factor (theta : ℝ) (p : ℕ) (sign : Bool) : ℂ :=
  if sign then phase theta p else -phase theta p

def offset (n p start : ℕ) : ℕ := (p + n - start) % n

def invertPosition (n p start length : ℕ) : ℕ :=
  if offset n p start < length
  then (start + length - 1 - offset n p start) % n
  else p

def invertSign (n p start length : ℕ) (sign : Bool) : Bool :=
  if offset n p start < length then !sign else sign

def kernel (length : ℕ) (theta : ℝ) : ℝ :=
  length + ∑ j ∈ Finset.range length,
    Real.cos (((length : ℝ) - 1 - 2 * (j : ℝ)) * theta)

def intensity {L : ℕ} (theta : ℝ) (eta : Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, kernel (j.val + 1) theta * eta j

def expectedMoment {L : ℕ} (theta : ℝ) (eta : Fin L → ℝ) : ℝ :=
  Real.exp (-intensity theta eta)

def pathHeight {L : ℕ} (eta : Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, (j.val + 1 : ℕ) * eta j

def design {L : ℕ} (theta : Fin L → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  fun k l => kernel (l.val + 1) (theta k)

def rowBound {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) (B : ℝ) : Prop :=
  ∀ k : Fin L, (∑ l : Fin L, |M k l|) ≤ B

def clippedLog (floor : ℝ) (z : ℂ) : ℝ := -Real.log (max floor ‖z‖)

/-- Real cosine projection after subtracting half the zero-frequency datum.
Coefficients beyond the known support are zero. -/
def cosinePart (n L d : ℕ) (W : ℕ → ℝ) : ℝ :=
  if d < L then
    (∑ k ∈ Finset.range n, (W k - W 0 / 2) * Real.cos (d * angle n k)) / n
  else 0

def classEstimate (n L : ℕ) (W : ℕ → ℝ) (j : Fin L) : ℝ :=
  cosinePart n L j.val W - cosinePart n L (j.val+2) W

def totalEstimate (n L : ℕ) (W : ℕ → ℝ) : ℝ :=
  cosinePart n L 0 W + cosinePart n L 1 W

def logMeans {L : ℕ} (n : ℕ) (eta : Fin L → ℝ) (k : ℕ) : ℝ :=
  -Real.log (expectedMoment (angle n k) eta)

end InversionMoments
