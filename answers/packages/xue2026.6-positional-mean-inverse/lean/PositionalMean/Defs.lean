import Mathlib

open scoped BigOperators

namespace PositionalMean

noncomputable def shiftWeight (a r : ℝ) (i j : ℕ) : ℝ :=
  (Nat.choose j i : ℝ) * (-a)^(j-i) / r^j

noncomputable def shiftedCoefficient (m i : ℕ) (a r : ℝ) (b : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.Ico i m, (shiftWeight a r i j : ℂ) * b j

noncomputable def amplification (m i : ℕ) (a r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i m, (Nat.choose j i : ℝ) * a^(j-i) / r^j

end PositionalMean
