import Mathlib

/-! Shared finite definitions. No stochastic process is defined in this draft. -/
-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace YuleAnomaly

def withinPairs : List ℝ → ℝ
  | [] => 0
  | x :: xs => x * (x - 1) / 2 + withinPairs xs

def crossPairs : List ℝ → ℝ
  | [] => 0
  | x :: xs => x * xs.sum + crossPairs xs

def productCounts (c : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun a => ys.map fun b => c * a * b

def squareMass : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ^ 2 + squareMass xs

def maxCount : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxCount xs)

def goodMass (K : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if x ≤ K then x else 0) + goodMass K xs

/-- One entry per plane binary shape with `m` internal vertices. -/
def counts : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => (List.finRange (m + 1)).flatMap fun k =>
      productCounts (Nat.choose m k.val) (counts k.val) (counts (m - k.val))
termination_by m => m
decreasing_by all_goals omega

def maxRankings (m : ℕ) : ℕ := maxCount (counts m)
def secondMass (m : ℕ) : ℕ := squareMass (counts m)

/-- The second-largest exponential order-statistic CDF, parametrized by survival. -/
def heightCDF (m : ℕ) (z : ℝ) : ℝ := (1 - z) ^ m * (1 + (m : ℝ) * z)

def lowerLog (rs : List ℝ) : ℝ := (rs.map fun r => 1 - r⁻¹).sum
def upperLog (rs : List ℝ) : ℝ := (rs.map fun r => r - 1).sum

end YuleAnomaly
-- END SHARED DEFINITIONS
