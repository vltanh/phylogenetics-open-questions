module

public import Mathlib

@[expose] public section
namespace StarVariance

/-- The even, nonconstant terms in the probabilists' Hermite covariance expansion.
    `a k` denotes the unnormalized coefficient of degree `2 * (k + 1)`.
    A Gaussian interpretation is not built into this definition: the comparison
    theorems explicitly require `HasSum` representations of the two covariances. -/
noncomputable def hermiteTerm (a : ℕ → ℝ) (rho : ℝ) (k : ℕ) : ℝ :=
  (a k) ^ 2 / (Nat.factorial (2 * (k + 1)) : ℝ) * rho ^ (2 * (k + 1))

end StarVariance
