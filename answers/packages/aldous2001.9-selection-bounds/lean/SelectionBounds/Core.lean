import Mathlib

namespace SelectionBounds

noncomputable section

open scoped BigOperators

def integratedGrowth (age birth death : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..age, Real.exp ((birth - death) * s)

def continuation (age birth death : ℝ) : ℝ :=
  let weight := birth * integratedGrowth age birth death
  weight / (1 + weight)

structure PairRates where
  age : ℝ
  extinction : ℝ
  highBirth : ℝ
  lowBirth : ℝ
  age_pos : 0 < age
  extinction_nonneg : 0 ≤ extinction
  low_pos : 0 < lowBirth
  birth_order : lowBirth ≤ highBirth

def rateRatio (rates : PairRates) : ℝ :=
  rates.highBirth / rates.lowBirth

def continuationRatio (rates : PairRates) : ℝ :=
  continuation rates.age rates.highBirth rates.extinction /
    continuation rates.age rates.lowBirth rates.extinction

def allocations (n : ℕ) : Finset ℕ := Finset.Icc 1 (n - 1)

def imbalance (n i : ℕ) : ℕ :=
  max (2 * i) n - min (2 * i) n

def foldAllocations (n : ℕ) (weights : ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ i ∈ allocations n, if imbalance n i = d then weights i else 0) /
    ∑ i ∈ allocations n, weights i

def referenceMass (n : ℕ) (r : ℝ) : ℕ → ℝ :=
  foldAllocations n (fun i => r ^ (i - 1))

def geometricWeight (n : ℕ) (q₁ q₂ : ℝ) (i : ℕ) : ℝ :=
  q₁ ^ (i - 1) * q₂ ^ (n - i - 1)

def geometricMass (n : ℕ) (q₁ q₂ : ℝ) : ℕ → ℝ :=
  foldAllocations n (geometricWeight n q₁ q₂)

def totalMass : List (ℕ × ℝ) → ℕ → ℝ
  | [], s => if s = 0 then 1 else 0
  | (n, x) :: rest, s =>
      ∑ d ∈ Finset.range (s + 1), referenceMass n x d * totalMass rest (s - d)

def maximumScore (totals : List ℕ) : ℕ :=
  (totals.map (fun n => n - 2)).sum

def totalTail (parameters : List (ℕ × ℝ)) (score : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc score (maximumScore (parameters.map Prod.fst)),
    totalMass parameters s

def benchmark (totals : List ℕ) (ratio : ℝ) (score : ℕ) : ℝ :=
  totalTail (totals.map (fun n => (n, ratio))) score

def actualParameters (pairs : List (ℕ × PairRates)) : List (ℕ × ℝ) :=
  pairs.map (fun (n, rates) => (n, continuationRatio rates))

def largestRatio (pairs : List (ℕ × PairRates)) : ℝ :=
  pairs.foldr (fun pair best => max (rateRatio pair.2) best) 1

def rejectedRatios (totals : List ℕ) (α : ℝ) (score : ℕ) : Set ℝ :=
  {r | 1 ≤ r ∧ benchmark totals r score ≤ α}

def lowerEndpoint (totals : List ℕ) (α : ℝ) (score : ℕ) : ℝ :=
  sSup (({1} : Set ℝ) ∪ rejectedRatios totals α score)

def criticalRate (age q : ℝ) : ℝ :=
  q / (age * (1 - q))

/-- Mixture against a common conditional daughter-shape kernel. -/
def shapeMass {Shape : Type} (n : ℕ) (q₁ q₂ : ℝ)
    (kernel : ℕ → Shape → ℝ) (shape : Shape) : ℝ :=
  (∑ i ∈ allocations n, geometricWeight n q₁ q₂ i * kernel i shape) /
    ∑ i ∈ allocations n, geometricWeight n q₁ q₂ i

def thinnedContinuation (birth survival : ℝ) : ℝ :=
  let weight := survival * (Real.exp birth - 1)
  weight / (1 + weight)

def pulseRatio (a ρ : ℝ) : ℝ :=
  let survival := Real.exp (-(ρ * a))
  thinnedContinuation (ρ * a) survival / thinnedContinuation a survival

end

end SelectionBounds
