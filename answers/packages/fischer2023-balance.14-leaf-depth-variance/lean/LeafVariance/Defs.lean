import Mathlib

namespace LeafVariance

/-- Coefficient of z^n in (1-4z)^(-r/2), as a finite rational product. -/
def coeffKernel (r : ℤ) (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, (4 * (k : ℚ) + 2 * (r : ℚ)) / ((k : ℚ) + 1)

/-- Number of ordered full binary trees with n leaves, for n > 0. -/
def catalanWeight (n : ℕ) : ℚ := -coeffKernel (-1) n / 2

/-- Sum of S^0 Q^1 over ordered trees, in coefficient form. -/
def series01 (n : ℕ) : ℚ :=
  (3 / 4 : ℚ) * coeffKernel (0) n +
  (1 / 2 : ℚ) * coeffKernel (3) n +
  (-3 / 4 : ℚ) * coeffKernel (2) n +
  (-1 / 4 : ℚ) * coeffKernel (-1) n +
  (-1 / 4 : ℚ) * coeffKernel (1) n

/-- Sum of S^0 Q^2 over ordered trees, in coefficient form. -/
def series02 (n : ℕ) : ℚ :=
  (9 / 8 : ℚ) * coeffKernel (0) n +
  (-19 : ℚ) * coeffKernel (6) n +
  (-65 / 8 : ℚ) * coeffKernel (3) n +
  (-7 / 8 : ℚ) * coeffKernel (5) n +
  (-5 / 2 : ℚ) * coeffKernel (2) n +
  (-3 / 8 : ℚ) * coeffKernel (1) n +
  (-1 / 8 : ℚ) * coeffKernel (-1) n +
  (19 / 2 : ℚ) * coeffKernel (7) n +
  (163 / 8 : ℚ) * coeffKernel (4) n

/-- Sum of S^1 Q^0 over ordered trees, in coefficient form. -/
def series10 (n : ℕ) : ℚ :=
  (-1 / 4 : ℚ) * coeffKernel (0) n +
  (-1 / 4 : ℚ) * coeffKernel (1) n +
  (1 / 4 : ℚ) * coeffKernel (-1) n +
  (1 / 4 : ℚ) * coeffKernel (2) n

/-- Sum of S^1 Q^1 over ordered trees, in coefficient form. -/
def series11 (n : ℕ) : ℚ :=
  (-3 / 8 : ℚ) * coeffKernel (0) n +
  (-27 / 8 : ℚ) * coeffKernel (5) n +
  (-13 / 8 : ℚ) * coeffKernel (4) n +
  (-3 / 8 : ℚ) * coeffKernel (1) n +
  (-1 / 4 : ℚ) * coeffKernel (2) n +
  (1 / 8 : ℚ) * coeffKernel (-1) n +
  (9 / 4 : ℚ) * coeffKernel (6) n +
  (29 / 8 : ℚ) * coeffKernel (3) n

/-- Sum of S^2 Q^0 over ordered trees, in coefficient form. -/
def series20 (n : ℕ) : ℚ :=
  (1 / 8 : ℚ) * coeffKernel (0) n +
  (1 / 2 : ℚ) * coeffKernel (2) n +
  (-5 / 8 : ℚ) * coeffKernel (4) n +
  (-5 / 8 : ℚ) * coeffKernel (3) n +
  (-1 / 8 : ℚ) * coeffKernel (-1) n +
  (1 / 8 : ℚ) * coeffKernel (1) n +
  (5 / 8 : ℚ) * coeffKernel (5) n

/-- Sum of S^2 Q^1 over ordered trees, in coefficient form. -/
def series21 (n : ℕ) : ℚ :=
  (3 / 16 : ℚ) * coeffKernel (0) n +
  (-48 : ℚ) * coeffKernel (8) n +
  (-495 / 16 : ℚ) * coeffKernel (4) n +
  (-209 / 8 : ℚ) * coeffKernel (7) n +
  (-189 / 16 : ℚ) * coeffKernel (5) n +
  (-1 / 16 : ℚ) * coeffKernel (-1) n +
  (3 / 16 : ℚ) * coeffKernel (1) n +
  (9 / 16 : ℚ) * coeffKernel (2) n +
  (163 / 16 : ℚ) * coeffKernel (3) n +
  (221 / 8 : ℚ) * coeffKernel (9) n +
  (1251 / 16 : ℚ) * coeffKernel (6) n

/-- Sum of S^3 Q^0 over ordered trees, in coefficient form. -/
def series30 (n : ℕ) : ℚ :=
  (-1 / 16 : ℚ) * coeffKernel (0) n +
  (-123 / 16 : ℚ) * coeffKernel (6) n +
  (-63 / 16 : ℚ) * coeffKernel (3) n +
  (-57 / 8 : ℚ) * coeffKernel (7) n +
  (-1 / 16 : ℚ) * coeffKernel (1) n +
  (1 / 16 : ℚ) * coeffKernel (-1) n +
  (7 / 16 : ℚ) * coeffKernel (2) n +
  (27 / 16 : ℚ) * coeffKernel (4) n +
  (45 / 8 : ℚ) * coeffKernel (8) n +
  (177 / 16 : ℚ) * coeffKernel (5) n

/-- Sum of S^4 Q^0 over ordered trees, in coefficient form. -/
def series40 (n : ℕ) : ℚ :=
  (1 / 32 : ℚ) * coeffKernel (0) n +
  (1 / 2 : ℚ) * coeffKernel (2) n +
  (-5391 / 32 : ℚ) * coeffKernel (9) n +
  (-651 / 4 : ℚ) * coeffKernel (10) n +
  (-459 / 2 : ℚ) * coeffKernel (6) n +
  (-407 / 32 : ℚ) * coeffKernel (3) n +
  (-1 / 32 : ℚ) * coeffKernel (-1) n +
  (1 / 32 : ℚ) * coeffKernel (1) n +
  (671 / 16 : ℚ) * coeffKernel (4) n +
  (727 / 16 : ℚ) * coeffKernel (5) n +
  (1029 / 32 : ℚ) * coeffKernel (7) n +
  (3315 / 32 : ℚ) * coeffKernel (11) n +
  (11193 / 32 : ℚ) * coeffKernel (8) n

def pdaMeanNumerator (n : ℕ) : ℚ :=
  (n : ℚ) * series01 n - series20 n

def pdaSecondNumerator (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 * series02 n - 2 * (n : ℚ) * series21 n + series40 n

def pdaMean (n : ℕ) : ℚ :=
  pdaMeanNumerator n / (catalanWeight n * (n : ℚ) ^ 2)

def pdaSecond (n : ℕ) : ℚ :=
  pdaSecondNumerator n / (catalanWeight n * (n : ℚ) ^ 4)

def pdaVariance (n : ℕ) : ℚ := pdaSecond n - pdaMean n ^ 2

def harmonic (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, 1 / ((k : ℚ) + 1)

def harmonic2 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, 1 / (((k : ℚ) + 1) ^ 2)

def yuleMean (n : ℕ) : ℚ :=
  2 * ((n : ℚ) + 1) * harmonic n / (n : ℚ) - 5 + 1 / (n : ℚ)

def yuleVariance (n : ℕ) : ℚ :=
  (124 * (n : ℚ) ^ 3 + 1095 * (n : ℚ) ^ 2 + 2336 * (n : ℚ) - 27) /
      (9 * (n : ℚ) ^ 3) -
  8 * ((n : ℚ) + 1) * (harmonic n) ^ 2 / (n : ℚ) ^ 2 -
  2 * (13 * (n : ℚ) ^ 2 + 98 * (n : ℚ) + 77) * harmonic n / (n : ℚ) ^ 3 -
  4 * ((n : ℚ) ^ 2 - 1) * harmonic2 n / (n : ℚ) ^ 2

end LeafVariance
