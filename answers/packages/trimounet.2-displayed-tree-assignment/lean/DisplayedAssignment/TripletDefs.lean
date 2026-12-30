module

public import DisplayedAssignment.RiskDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

def binProbability (n : ℕ) (x y : ℝ) (j : ℕ) : ℝ :=
  n.choose j * x ^ j * y ^ (n - j)

def fairTail (m k : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), if k ≤ j then binProbability m (1 / 2) (1 / 2) j else 0

def tripleTailRisk (n : ℕ) (p q r α : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), ∑ j ∈ range (m + 1), if fairTail m j ≤ α then
    n.choose m * r ^ (n - m) * binProbability m p q j else 0

def guideProbability (p residual : Bool → ℝ) (i : Option Bool) : ℝ :=
  ∑ b : Bool, p b * (residual b / 3 + if i = some b then 1 - residual b else 0)

end DisplayedAssignment
