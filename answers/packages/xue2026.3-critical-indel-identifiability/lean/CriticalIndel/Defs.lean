module

public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators Polynomial

namespace CriticalIndel

/-- The two population observables on a positive critical branch. -/
def criticalMoments (rootCount scaledTime : ℝ) : ℝ × ℝ :=
  (rootCount, 2 * rootCount * scaledTime)

def branchMean {α : Type*} [Fintype α] (mass length : α → ℝ) : ℝ :=
  ∑ x, mass x * length x

/-- Cross-moment under a product law conditional on a hidden ancestor. -/
def branchCrossMoment {I L R : Type*} [Fintype I] [Fintype L] [Fintype R]
    (weights : I → ℝ) (left : I → L → ℝ) (right : I → R → ℝ)
    (leftSize : L → ℝ) (rightSize : R → ℝ) : ℝ :=
  ∑ i, weights i * (∑ a, ∑ b, left i a * right i b * (leftSize a * rightSize b))

def denominator (h : ℝ) : ℝ[X] :=
  Polynomial.C (1 + h) - Polynomial.C h * Polynomial.X

def numerator (h : ℝ) : ℝ[X] :=
  Polynomial.C h + Polynomial.C (1 - h) * Polynomial.X

/-- Right hand side of the finite observable identity, with zero-based positions. -/
def orderedPolynomial (m : ℕ) (h : ℝ) (coefficients : Fin m → ℝ) : ℝ[X] :=
  ∑ i, Polynomial.C (coefficients i * (h / (1 + h)) ^ i.val) *
    numerator h ^ (m - 1 - i.val) * denominator h ^ i.val

end CriticalIndel
