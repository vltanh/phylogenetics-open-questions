import Mathlib

noncomputable section

open scoped BigOperators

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

end InversionMoments
