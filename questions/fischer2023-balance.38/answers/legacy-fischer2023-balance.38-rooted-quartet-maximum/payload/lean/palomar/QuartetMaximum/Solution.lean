module
public import QuartetMaximum.Main

@[expose] public section

namespace QuartetMaximumChallenge
open QuartetMaximum Filter Topology

/-- The scaled maximum bounds every tree and gives equality exactly at recursively balanced trees. -/
theorem maximum (t : Tree) :
    168*(quartets t : ℤ)≤numerator (leaves t) ∧
    (168*(quartets t : ℤ)=numerator (leaves t) ↔ evenlySplit t) := by
  exact QuartetMaximum.maximum t

/-- An optimizing tree exists at each positive order. -/
theorem attained (n : ℕ) (pos : 0<n) :
    ∃ t, leaves t=n ∧ 168*(quartets t : ℤ)=numerator n := by
  exact QuartetMaximum.attained n pos

/-- The quadratic correction has the signed bounds in the paper, including the explicit remainder. -/
theorem correction_upper (n : ℕ) :
    0≤correction n ∧ 5*correction n ≤ 24*(n:ℤ)^2+12*n*(n.log2+1 : ℕ) := by
  exact ⟨QuartetMaximum.correction_nonneg n,QuartetMaximum.correction_upper n⟩

/-- Powers of two and alternating binary orders give exact examples at both ends of the quadratic scale. -/
theorem subsequences (k : ℕ) : correction (2^k)=0 ∧
    5*correction (alternating k)=24*(alternating k:ℤ)*((alternating k:ℤ)-1) ∧
    5*correction (alternating k+1)=12*(alternating k:ℤ)*((alternating k:ℤ)-1) := by
  exact ⟨QuartetMaximum.power_exact k,QuartetMaximum.alternating_exact k⟩

/-- The normalized correction has lower limit zero and upper limit twenty-four fifths. -/
theorem fluctuation_limits :
    liminf relativeCorrection atTop=0 ∧ limsup relativeCorrection atTop=(24:ℝ)/5 := by
  exact QuartetMaximum.fluctuation_limits

end QuartetMaximumChallenge
