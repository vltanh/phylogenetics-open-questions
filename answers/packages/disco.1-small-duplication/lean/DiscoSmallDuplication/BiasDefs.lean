module
public import DiscoSmallDuplication.Defs

@[expose] public noncomputable section

namespace DiscoSmallDuplication

/-- Contribution from a pair of species with one birth each. -/
def pairWeight (a b r x y : ℝ) : ℝ :=
  a*x*y + b*(x*(r-y) + y*(r-x))

/-- Probability of one birth and distinct lineages at the top of a unit branch. -/
def separation (d c : ℝ) : ℝ :=
  d * Real.exp (-2*d) * (∫ x in (0 : ℝ)..1, Real.exp ((d-c)*x))

def referenceGap (d k : ℝ) : ℝ :=
  k * Real.exp (-2*d) * (separation d 1 - separation d 2)^2

end DiscoSmallDuplication
