module

public import NNISPRGap.Fit

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def uniformJC (E : Type) [Fintype E] : Measure (E → ℝ) :=
  (volume {a : E → ℝ | legal a})⁻¹ • (volume.restrict {a : E → ℝ | legal a})

def fullSupport {E : Type} (μ : Measure (E → ℝ)) : Prop :=
  ∀ l u : E → ℝ, (∀ e, 0 < l e ∧ l e < u e ∧ u e < 3/4) →
    0 < μ.real (Set.Icc l u)

def chance {X : Type} [Fintype X] (p : Distribution X) (A : X → Prop) : ℝ :=
  ∑ x, if A x then p x else 0

def iid {X : Type} (p : Distribution X) (N : ℕ) : Distribution (Fin N → X) :=
  fun d => ∏ j, p (d j)

def tally {X : Type} {N : ℕ} (A : X → Prop) (d : Fin N → X) : ℝ :=
  ∑ j, if A (d j) then (1 : ℝ) else 0


end NNISPRGap
