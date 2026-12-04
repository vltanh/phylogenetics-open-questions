import Mathlib

open scoped BigOperators

namespace UnstickingBootstrapDraft

noncomputable def maxOn {J : Type*} (active : Finset J)
    (nonempty : active.Nonempty) (value : J → ℝ) : ℝ :=
  active.sup' nonempty value

noncomputable def fixedInfluence (theta mean fold : ℝ) : ℝ :=
  theta * (fold - mean)

noncomputable def fittedInfluence (theta mean slope fold : ℝ) : ℝ :=
  fixedInfluence theta mean fold -
    (mean / slope) * (Real.exp (theta * fold) - 1)

noncomputable def pairedError {J : Type*} (active : Finset J)
    (nonempty : active.Nonempty) (fitted fixed : J → ℝ) : ℝ :=
  maxOn active nonempty fitted - maxOn active nonempty fixed

noncomputable def clippedLogCorrection (fitted average : ℝ) : ℝ :=
  min 0 (2 * fitted - average)

end UnstickingBootstrapDraft
