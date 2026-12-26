module

public import LocusQuartets.Defs

set_option autoImplicit false

public noncomputable section

namespace LocusQuartetsChallenge

open LocusQuartets
open Filter

theorem six_lineage_class_totals :
    twoTwoHistories.length = 2700 ∧
    twoTwoTotal Split.ab_cd = 452 ∧
    twoTwoTotal Split.ac_bd = 420 ∧
    twoTwoTotal Split.ad_bc = 420 := by
  sorry

theorem group_advantage :
    ((twoTwoTotal Split.ab_cd : ℚ) - twoTwoTotal Split.ac_bd) /
      twoTwoHistories.length = 8/675 := by
  sorry

theorem reference_class_lower (d : ℝ) (positive : 0 < d) (small : d ≤ 1/10^7) :
    d^2 / 10800 < classContrast d := by
  sorry

theorem positive_loss_class_gap (d : ℝ) (positive : 0 < d) (small : d ≤ 1/10^7)
    (m : CoupledMeans d (d^3) (d^4)) :
    d^2 / 30000 < m.withLossResolved := by
  sorry

theorem eventual_discordant_preference (scoreGap : ℕ → ℝ) (g : ℝ) (positive : 0 < g)
    (converges : Filter.Tendsto scoreGap Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, 0 < scoreGap n := by
  sorry

end LocusQuartetsChallenge
