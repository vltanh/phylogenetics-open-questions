import Mathlib

noncomputable section

open scoped BigOperators

namespace CertifiedWeightedLs

def pairSums (d : Fin 3 × Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  d (i, 0) + d (i, 1)

def reciprocalWeights (w : Fin 3 × Fin 2 → ℝ) (i : Fin 3) : ℝ :=
  (w (i, 0))⁻¹ + (w (i, 1))⁻¹

def fitLoss {P : Type*} (pairs : Finset P) (w d x : P → ℝ) : ℝ :=
  ∑ p ∈ pairs, w p * (d p - x p) ^ 2

def pairSumLoss (c s x : Fin 3 → ℝ) : ℝ :=
  ∑ h, (s h - x h) ^ 2 / c h

def meanTwo (c s : Fin 3 → ℝ) (j k : Fin 3) : ℝ :=
  (s j / c j + s k / c k) / ((c j)⁻¹ + (c k)⁻¹)

def meanAll (c s : Fin 3 → ℝ) : ℝ :=
  (∑ h, s h / c h) / (∑ h, (c h)⁻¹)

def splitConstraint (i j k : Fin 3) (x : Fin 3 → ℝ) : Prop :=
  x j = x k ∧ x i ≤ x j

noncomputable def localCost (c s : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  if s i ≤ meanTwo c s j k then (s j - s k) ^ 2 / (c j + c k)
  else ∑ h, (s h - meanAll c s) ^ 2 / c h

def distinctIndices (i j k : Fin 3) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k

/-- Two endpoints in different components after removing a common vertex. -/
def throughCount {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    (a : A → C) (b : B → C) : ℕ :=
  ((Finset.univ : Finset (A × B)).filter (fun q => a q.1 ≠ b q.2)).card

def splitThreshold (a₁ a₂ b₁ b₂ : ℕ) : ℕ :=
  min a₁ a₂ * min b₁ b₂

def oddProducts : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 3) * oddProducts n

end CertifiedWeightedLs
