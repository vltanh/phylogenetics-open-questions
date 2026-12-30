module

public import BirthDeathDiversity.AnalyticDefs
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open scoped BigOperators

/-- Integer-beta normalizer, expressed entirely with factorials. -/
def integerBetaNormalizer (p q : ℕ) : ℝ :=
  (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)

/-- A finite polynomial antiderivative of `x^p * (1-x)^q`. -/
def betaPrimitive (p q : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1),
    (-1 : ℝ) ^ j * (q.choose j : ℝ) * x ^ (p + j + 1) / (p + j + 1 : ℕ)

/-- An explicit rational expression at rational endpoints. -/
def betaCellMassFormula (p q : ℕ) (a b : ℝ) : ℝ :=
  (betaPrimitive p q b - betaPrimitive p q a) / integerBetaNormalizer p q

end BirthDeathDiversity
