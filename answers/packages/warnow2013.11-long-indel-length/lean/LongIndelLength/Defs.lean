module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace LongIndelLength

abbrev JointTable (q : ℕ) := Matrix (Fin q) (Fin q) ℝ

def jointProbability {q : ℕ} (table : JointTable q) : Prop :=
  (∀ i j, 0 ≤ table i j) ∧ ∑ i, ∑ j, table i j = 1

noncomputable def jointTable {q : ℕ} (stationary : Fin q → ℝ)
    (left right : JointTable q) : JointTable q :=
  left.transpose * Matrix.diagonal stationary * right

noncomputable def logDet {q : ℕ} (table : JointTable q) : ℝ :=
  -Real.log table.det

noncomputable def entrywiseDist {q : ℕ} (left right : JointTable q) : ℝ :=
  ∑ i, ∑ j, |left i j - right i j|

noncomputable def alignmentTolerance {ResiduePair : Type*} [DecidableEq ResiduePair]
    (correct estimated : Finset ResiduePair) : ℝ :=
  1 - ((correct ∩ estimated).card : ℝ) / (max correct.card estimated.card : ℕ)

noncomputable def frequency {Pair State : Type*} [DecidableEq State]
    (matching : Finset Pair) (letters : Pair → State) (state : State) : ℝ :=
  ((matching.filter fun pair => letters pair = state).card : ℝ) / (matching.card : ℝ)

noncomputable def entryTolerance (alphabet : ℕ) (detFloor internal : ℝ) : ℝ :=
  detFloor * (1 - Real.exp (-internal / 4)) / (alphabet : ℝ) ^ 2

noncomputable def cappedMoment (rootLength cap survival theta : ℝ) : ℝ :=
  (1 - survival + survival * Real.exp (-theta)) ^ (rootLength / cap)

noncomputable def cappedFailure (rootLength cap survival epsilon : ℝ) : ℝ :=
  Real.exp (-(rootLength * survival * epsilon ^ 2) / (2 * cap))

noncomputable def tilt (limit epsilon momentRatio : ℝ) : ℝ :=
  if momentRatio = 0 then limit else min limit (epsilon / (2 * momentRatio))

noncomputable def lightTailFailure (rootLength survival epsilon tiltValue : ℝ) : ℝ :=
  Real.exp (-(rootLength * survival * epsilon * tiltValue) / 2)

noncomputable def secondMomentFailure (exposure integratedSecond rootLength epsilon : ℝ) : ℝ :=
  Real.exp (2 * exposure) * integratedSecond / (epsilon ^ 2 * rootLength)

noncomputable def conditionalFailure {Pair : Type*} [Fintype Pair] (alphabet : ℕ)
    (coverage tolerance : Pair → ℝ) (entryLimit : ℝ) : ℝ :=
  ∑ pair, 2 * (alphabet : ℝ) ^ 2 *
    Real.exp (-2 * coverage pair * (entryLimit - tolerance pair) ^ 2)

noncomputable def lengthNeeded (pairs alphabet : ℕ)
    (survival exponent entryMargin delta : ℝ) : ℝ :=
  (max (Real.log (2 * pairs / delta) / exponent)
       (Real.log (4 * pairs * (alphabet : ℝ) ^ 2 / delta) / entryMargin ^ 2))
    / survival

end LongIndelLength
