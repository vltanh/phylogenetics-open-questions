module

public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators

namespace AlphabetWord

def denominator (c : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 + c) - Polynomial.C c * Polynomial.X

def numerator (beta c : ℝ) : Polynomial ℝ :=
  denominator c - Polynomial.C beta * (1 - Polynomial.X)

def positionPolynomial (m : ℕ) (beta c q : ℝ)
    (values : Fin m → ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.C (values i * q ^ i.val) *
    numerator beta c ^ (m - 1 - i.val) * denominator c ^ i.val

def diagonalConjugate {A : Type*} (s : A → ℝ) (k : A → A → ℝ) (i j : A) : ℝ :=
  s i * k i j / s j

def equalInputRow {A : Type*} [DecidableEq A] (pi : A → ℝ) (rho : ℝ)
    (root observed : A) : ℝ :=
  (if root = observed then rho else 0) + (1 - rho) * pi observed

end AlphabetWord
