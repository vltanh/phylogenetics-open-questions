module

public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators

namespace OptimalQuartetRates

/-- Sister and nonsister correlation on the balanced MSC quartet. -/
def sister (r τ : ℝ) : ℝ := Real.exp (-r * τ) / (1 + r)

def nonsister (r τ f : ℝ) : ℝ := sister r τ * Real.exp (-r * f)

/-- Contributions from two odd lineages in a sister population. -/
def stay (r f : ℝ) : ℝ := Real.exp (-(1 + r) * f)

def merge (r f : ℝ) : ℝ := (1 - stay r f) / (1 + r)

def fourth (r τ f : ℝ) : ℝ :=
  Real.exp (-2 * r * τ) *
    (merge r f ^ 2 + 2 * merge r f * stay r f / (1 + r) +
      3 * stay r f ^ 2 / ((3 + r) * (1 + r)))

def matching (r τ f : ℝ) : ℝ :=
  (1 + 2 * sister r τ - 4 * nonsister r τ f + fourth r τ f) / 8

def rival (r τ f : ℝ) : ℝ := (1 - 2 * sister r τ + fourth r τ f) / 8

def affinity (p q : ℝ) : ℝ := 1 - (Real.sqrt p - Real.sqrt q) ^ 2

def exponent (r τ f : ℝ) : ℝ :=
  -Real.log (affinity (matching r τ f) (rival r τ f))

def heightTerm (τ r : ℝ) : ℝ := ((1 + r) * Real.exp (τ * r) - 1) / r

def rateDenominator (τ r : ℝ) : ℝ :=
  2 * heightTerm τ r ^ 2 + 4 / (r * (3 + r))

def coefficient (τ r : ℝ) : ℝ := 1 / rateDenominator τ r

def Maximizes (criterion : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ s, 0 < s → criterion s ≤ criterion r

/-- Complementary signs have equal probabilities and are grouped. -/
def pattern (u v w : ℝ) (a b c d : ℝ) : ℝ :=
  (1 + (a*b + c*d)*u + (a*c + a*d + b*c + b*d)*v + a*b*c*d*w) / 16

def distributionAffinity {α : Type*} (support : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ x ∈ support, Real.sqrt (p x * q x)

end OptimalQuartetRates
