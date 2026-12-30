module

public import FullTripletDP.ChainDefs

@[expose] public section

namespace FullTripletDP

/-- Normalized excess per triple, extended by its trivial upper bound at small sizes. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  if n < 3 then 2 else (best n : ℝ) / choose3 n

noncomputable def infExcess : ℝ := ⨅ n, ratio n

/-- Six times the homogeneous cubic part of a chain link. -/
def cubic (a b c d : ℕ) : ℕ :=
  3 * (d * ((a + b + c)^2 + 2 * a * (b + c)) + c * (a^2 + 2 * a * b))

def ratioBound (r : ℝ) : Prop :=
  ∀ a b c d : ℕ, 0 < a + b + c → 0 < d →
    (cubic a b c d : ℝ) ≤ r * (((a : ℝ) + b + c + d)^3 - d^3)

end FullTripletDP
