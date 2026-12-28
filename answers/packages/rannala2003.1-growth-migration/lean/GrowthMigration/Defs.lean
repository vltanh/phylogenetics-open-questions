module

public import Mathlib

@[expose] public section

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

open MeasureTheory Set
open scoped ENNReal

noncomputable section

universe uHistory

variable {History : Type uHistory} [MeasurableSpace History]

def evidence (proposal : Measure History) (weight : History → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, weight x ∂proposal

def posterior (proposal : Measure History) (weight : History → ℝ≥0∞) : Measure History :=
  (evidence proposal weight)⁻¹ • proposal.withDensity weight

def acceptance (weight : History → ℝ≥0∞) (current candidate : History) : ℝ≥0∞ :=
  min 1 (weight candidate / weight current)

def step (proposal : Measure History) (weight : History → ℝ≥0∞)
    (current : History) : Measure History :=
  let moved := proposal.withDensity (acceptance weight current)
  moved + (1 - moved Set.univ) • Measure.dirac current

def after (kernel : History → Measure History) : ℕ → Measure History → Measure History
  | 0, initial => initial
  | k + 1, initial => (after kernel k initial).bind kernel

def tv (left right : Measure History) : ℝ :=
  sSup {d : ℝ | ∃ s : Set History, MeasurableSet s ∧
    d = |(left s).toReal - (right s).toReal|}

def mixedRefresh (proposal : Measure History) (weight : History → ℝ≥0∞)
    (fraction : ℝ≥0∞) (localStep : History → Measure History) (x : History) : Measure History :=
  (1 - fraction) • localStep x + fraction • step proposal weight x

end

end GrowthMigration
