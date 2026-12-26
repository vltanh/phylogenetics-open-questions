module

public import JointBalance.Defs

public section

namespace JointBalance

open scoped BigOperators

theorem eligible_count_bound (t : Tree) : (leaves t : ℚ) ≤ 3 * (sumT eligible t + 1) := by
  sorry

theorem weighted_count_bound (t : Tree) : (3/4 : ℚ) * sumT eligible t ≤ sumT wt t := by
  sorry

theorem fringe_sizes_and_heights (i : Fin 4) :
    leaves (fringes i) = 7 ∧ height (fringes i) = 4 := by
  sorry

theorem fringe_values (i : Fin 4) :
    totals (fringes i) =
      (![![49/12, -1/12, -1/4], ![43/12, 0, -1/3],
         ![49/12, 0, -1/4], ![49/12, -1/2, -1/2]] : Fin 4 → Fin 3 → ℚ) i := by
  sorry

theorem fringe_determinant : differences.det = 1/96 := by
  sorry

theorem covariance_partial_fractions (r : ℚ) (hr : 2 ≤ r) (i : Fin 3) :
    pairedMoment r i = coeff i 0 / (2 * r + 1) + coeff i 1 / (r - 1) +
      coeff i 2 / r + coeff i 3 / r ^ 2 + coeff i 4 / r ^ 3 := by
  sorry

theorem covariance_constant_arithmetic (L z2 z3 : ℚ) (i : Fin 3) :
    coeff i 0 * (L - 4/3) - coeff i 2 +
      coeff i 3 * (z2 - 1) + coeff i 4 * (z3 - 1) =
    (![55/27 - 16 * L / 9 - z2 / 3,
      2 * L / 9 - 7/54 + z2 / 6,
      74 * L / 9 - 224/27 + 13 * z2 / 6 - z3 / 2] : Fin 3 → ℚ) i := by
  sorry

end JointBalance
