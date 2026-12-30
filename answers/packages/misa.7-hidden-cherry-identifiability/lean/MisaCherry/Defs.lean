import Mathlib

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

noncomputable section

namespace MisaCherry

/-- Jukes--Cantor edge attenuation; multiplying attenuations adds path lengths. -/
noncomputable def attenuation (d : ℝ) : ℝ := Real.exp (-4 * d / 3)

/-- Positive finite cherry branches, allowing a zero length as a boundary. -/
def Admissible (u a b : ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1

def denominator (k : ℕ) (p : ℝ) : ℝ :=
  3 * (4 : ℝ) ^ k - (1 + 3 * p) ^ k

/-- Equation (4) of Balaban--Mirarab, after taking its k-th power and
clearing the common factor 4^k. This is (1 - observed distance)^k. -/
noncomputable def mixturePower (k : ℕ) (dA dB dAB : ℝ) : ℝ :=
  2 * ((1 + 3 * attenuation dA) ^ k + (1 + 3 * attenuation dB) ^ k -
    (1 + 3 * attenuation ((dA + dB + dAB) / 2)) ^ k) /
    denominator k (attenuation dAB)

/-- Response of a hidden cherry at a known attachment vertex. -/
def response (k : ℕ) (u a b z : ℝ) : ℝ :=
  2 * ((1 + 3 * u * a * z) ^ k + (1 + 3 * u * b * z) ^ k -
    (1 + 3 * u * (a * b) * z) ^ k) / denominator k (a * b)

noncomputable def observation (k : ℕ) (u a b z : ℝ) : ℝ :=
  1 - Real.rpow (response k u a b z) (1 / (k : ℝ))

noncomputable def branchLength (x : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log x

def moment (u a b : ℝ) (j : ℕ) : ℝ :=
  u ^ j * (a ^ j + b ^ j - (a * b) ^ j)

def coefficient (k : ℕ) (u a b : ℝ) (j : ℕ) : ℝ :=
  2 / denominator k (a * b) * (k.choose j : ℝ) * 3 ^ j * moment u a b j

def profile (k : ℕ) (u a b : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (coefficient k u a b j)

def SameCherry (u a b v c d : ℝ) : Prop :=
  u = v ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

namespace Chebyshev

noncomputable def profile {n : ℕ} (w a : Fin n → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ i, w i * (1 + a i * z) ^ k

end Chebyshev

end MisaCherry
-- END SHARED DEFINITIONS
