module

public import NNISPRGap.Failures

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def covered {n N : ℕ} {E X : Type} [Fintype E] (q : Scale n)
    (f : Report E X) (d : Fin N → X) (w : ℝ) : Prop :=
  Real.exp (-gap q N) * peak f d ≤ w ∧ w ≤ peak f d

def prior {E : Type} (μ : Measure (E → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ a ∂μ, legal a) ∧ fullSupport μ


end NNISPRGap
