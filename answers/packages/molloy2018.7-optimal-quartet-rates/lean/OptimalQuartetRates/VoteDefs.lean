module

public import OptimalQuartetRates.Defs

@[expose] public noncomputable section

namespace OptimalQuartetRates

def win (a b c : ℕ) : ℝ :=
  if a < b ∨ a < c then 0
  else 1 / (1 + (if b = a then 1 else 0) + (if c = a then 1 else 0))

def voteChance (p : ℝ) (a b c : ℕ) : ℝ :=
  p * win (a+1) b c +
  ((1-p)/2) * win a (b+1) c +
  ((1-p)/2) * win a b (c+1)

end OptimalQuartetRates
