module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

namespace ExchangeableClades

open scoped BigOperators

/-- The per-subset Lambda-coalescent kernel when `n` untagged blocks are present
and `k` of them join the two tagged blocks. -/
def lambdaKernel (n k : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ k * (1 - Polynomial.X) ^ (n - k)

/-- A finite atomic Lambda measure, represented by weights and locations. -/
def lambdaAtomicRate {m : ℕ} (weight location : Fin m → ℝ) (n k : ℕ) : ℝ :=
  ∑ j, weight j * location j ^ k * (1 - location j) ^ (n - k)

/-- The per-subset rate specified by an arbitrary linear functional on polynomials.
Integration against a finite Lambda measure is the motivating interpretation. -/
def lambdaFunctionalRate (L : Polynomial ℝ →ₗ[ℝ] ℝ) (n k : ℕ) : ℝ :=
  L (lambdaKernel n k)

end ExchangeableClades
