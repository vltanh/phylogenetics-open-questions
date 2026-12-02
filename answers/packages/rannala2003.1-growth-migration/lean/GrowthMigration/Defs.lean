import Mathlib

open scoped BigOperators

namespace GrowthMigration

noncomputable def hazard (v g atTime : ℝ) : ℝ := v * Real.exp (g * atTime)

noncomputable def cumulativeHazard (v g delay : ℝ) : ℝ :=
  if g = 0 then v * delay else v * (Real.exp (g * delay) - 1) / g

noncomputable def inverseClock (v g threshold : ℝ) : ℝ :=
  if g = 0 then threshold / v else Real.log (1 + g * threshold / v) / g

noncomputable def gammaKernel (α β z : ℝ) : ℝ := z ^ (α - 1) * Real.exp (-β * z)

noncomputable def scaleKernel (events : ℕ) (exposure z : ℝ) : ℝ :=
  z ^ events * Real.exp (-exposure * z)

noncomputable def refreshAccept (atCurrent atProposed : ℝ) : ℝ :=
  min 1 (atProposed / atCurrent)

end GrowthMigration
