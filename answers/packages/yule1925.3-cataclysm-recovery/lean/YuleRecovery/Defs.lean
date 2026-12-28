import Mathlib

namespace YuleRecovery

/-- Geometric PGF on positive integers, with mean 1+x (x ≥ 0). -/
noncomputable def geom (x z : ℝ) : ℝ := z / (1 + x * (1-z))

/-- Probability a genus with geometric odds x survives a p-thinning. -/
noncomputable def survival (p x : ℝ) : ℝ := p * (1+x) / (1+p*x)

/-- Geometric odds after thinning and further geometric branching. -/
def recoveryOdds (p x y : ℝ) : ℝ := p*x + y + p*x*y

def Odds := {x : ℝ // 0 ≤ x}

end YuleRecovery
