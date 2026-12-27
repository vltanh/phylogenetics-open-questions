module

public import ReticulationMoments.Optimal

public import ReticulationMoments.Inference

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable [Fintype R] [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

theorem rectangular_moments_recover (model : Model R I X) (μ ν : Law R)
    (_normal : normalized model) (left : hasLeftInverse model)
    (obs : ∀ x, observedLaw model μ x = observedLaw model ν x) :
    ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a := by
  exact recovery_by_inversion model μ ν left obs

theorem joint_atom_lower_bound (model : Model R I X) (μ : Law R) (full : FullSupport μ)
    (_normal : normalized model) (left : hasLeftInverse model) {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ) (_pos : ∀ j, 0 < weight j)
    (_mass : ∑ j : Fin k, weight j = 1)
    (obs : ∀ x, observedLaw model μ x = finiteObservation model nodes weight x) :
    (∏ r : R, atomCount model r) ≤ k := by
  exact signed_atom_lower_bound model μ full left nodes weight obs

end

end ReticulationMoments.Proof
