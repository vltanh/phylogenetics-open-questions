module

public import CalibratedDates.NetworkDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

def expectation (P : Measure (PairIndex → ℝ)) (f : (PairIndex → ℝ) → ℝ) := ∫ y, f y ∂P

structure Reports (Q : Measure Ω) (w : I → ℝ) (Y : I → Ω → PairIndex → ℝ)
    (P : Measure (PairIndex → ℝ)) (ρ d : ℝ) : Prop where
  rate : ErrorRate ρ
  step : 0 < d
  measured : ∀ i, Measurable (Y i)
  independent : iIndepFun Y Q
  law : ∀ i f, Measurable f → InRange f →
    (∫ z, f (Y i z) ∂Q) = observed ρ (dates d) (expectation P) f
  unit : ∑ i, w i = 1
  nonneg : ∀ i, 0 ≤ w i

end CalibratedDates
