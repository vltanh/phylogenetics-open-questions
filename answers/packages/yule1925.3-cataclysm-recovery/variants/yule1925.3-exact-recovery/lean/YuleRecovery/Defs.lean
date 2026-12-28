import Mathlib

noncomputable section

namespace YuleRecovery

/-- Geometric pgf on positive integers, indexed by mean minus one. -/
def G (k z : ℝ) : ℝ := z / (1 + k * (1 - z))

/-- Survival probability of a geometrically distributed genus under Bernoulli thinning. -/
def W (k p : ℝ) : ℝ := p * (1 + k) / (1 + k * p)

/-- Geometric odds after two consecutive pure-birth periods. -/
def K (k l : ℝ) : ℝ := k + l + k * l

abbrev Odds := {k : ℝ // 0 ≤ k}

end YuleRecovery
