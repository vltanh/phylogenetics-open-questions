module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace FamilyCount
open scoped BigOperators

def rate (θ : ℝ) (j : ℕ) := (j:ℝ)*(j-1+θ)/2
def freeze (θ : ℝ) (j : ℕ) := θ/((j:ℝ)-1+θ)

/-- Sum over independent Boolean marks, in descending-rank order. -/
def markAverage : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | q::qs, f => (1-q)*markAverage qs f + q*markAverage qs (fun k => f (k+1))

def futureLoss (qs : List ℝ) := (qs.map (fun q => 1-q)).sum

def moment (n : ℕ) (θ : ℝ) :=
  ∏ i ∈ Finset.range n, rate θ (i+3)/(rate θ (i+3)-rate θ 2)

def prefactor (n : ℕ) (θ : ℝ) :=
  (n:ℝ)*(n-1)*(θ+2)*(θ+3)/(2*(θ+1)*(n+θ)*(n+θ+1))

/-- Exact tick-count normalizer and unnormalized geometric remainder bound. -/
def poissonWeight (μ : ℝ) (k : ℕ) := μ^k/(k.factorial:ℝ)
def tailBound (μ : ℝ) (r : ℕ) :=
  poissonWeight μ (r+1)/(1-μ/(r+2))

end FamilyCount
-- END SHARED DEFINITIONS
