import Mathlib

noncomputable section

open scoped BigOperators ENNReal Topology

namespace AffineBoundary

def thinning (p z : ℝ) : ℝ := 1 - p + p * z

def prefixPGF (q p z : ℝ) : ℝ :=
  (1 - q * thinning p z) / (1 - q * z)

def exponentPGF (q p a z : ℝ) : ℝ :=
  Real.rpow (prefixPGF q p z) a

def integralPGF (μ γ q t z : ℝ) : ℝ :=
  Real.exp (γ * ∫ s in (0 : ℝ)..t,
    (1 - q) * thinning (Real.exp (-μ * s)) z /
      (1 - q * thinning (Real.exp (-μ * s)) z) - 1)

def RationalGerm (f : ℝ → ℝ) : Prop :=
  ∃ numerator denominator : Polynomial ℝ,
    denominator.eval 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ), f z = numerator.eval z / denominator.eval z

def continuation (q p : ℝ) : ℝ :=
  q * p / (1 - q + q * p)

def normalizedFirst (a q r : ℝ) : ℝ := a * (q - r)

def normalizedSecond (a q r : ℝ) : ℝ :=
  normalizedFirst a q r * (normalizedFirst a q r + q + r) / 2

def normalizedThird (a q r : ℝ) : ℝ :=
  ((normalizedFirst a q r + 2 * (q + r)) * normalizedSecond a q r -
    q * r * normalizedFirst a q r) / 3

def prefixWeight (q p : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then p + (1 - p) * (1 - q) else (1 - p) * (1 - q) * q ^ k

def wordWeight {α : Type} (π : α → ℝ≥0∞) (word : List α) : ℝ≥0∞ :=
  (word.map π).prod

def scan {α : Type} (p : ℝ≥0∞) (M : α → α → ℝ≥0∞) :
    List α → List α → ℝ≥0∞
  | [], [] => 1
  | [], _ :: _ => 0
  | a :: xs, [] => (1 - p) * scan p M xs []
  | a :: xs, b :: ys =>
    (1 - p) * scan p M xs (b :: ys) + p * M a b * scan p M xs ys

def wordKernel {α : Type} (q p : ℝ≥0∞) (π : α → ℝ≥0∞)
    (M : α → α → ℝ≥0∞) (x y : List α) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (y.length + 1),
    prefixWeight q p k * wordWeight π (y.take k) * scan p M x (y.drop k)

def matrixProduct {α : Type} [Fintype α] (A B : α → α → ℝ≥0∞) (i j : α) : ℝ≥0∞ :=
  ∑ k : α, A i k * B k j

def IsStochastic {α : Type} [Fintype α] (M : α → α → ℝ≥0∞) : Prop :=
  ∀ a, ∑ b : α, M a b = 1

def IsStationary {α : Type} [Fintype α] (π : α → ℝ≥0∞) (M : α → α → ℝ≥0∞) : Prop :=
  ∀ b, ∑ a : α, π a * M a b = π b

def PositiveGeometric (law : ℝ → ℕ → ℝ) : Prop :=
  ∀ t > 0, ∃ p r : ℝ, 0 ≤ r ∧ r < 1 ∧
    ∀ k : ℕ, 1 ≤ k → law t k = p * r ^ (k - 1)

end AffineBoundary
