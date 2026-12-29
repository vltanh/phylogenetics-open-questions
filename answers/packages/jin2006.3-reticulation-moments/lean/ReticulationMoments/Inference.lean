module

public import ReticulationMoments.Rules

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem rectangular_moments_suffice (model : Model R I X) (μ ν : Law R)
    (hm : ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a) :
    ∀ x, observedLaw model μ x = observedLaw model ν x := by
  exact forward model (expect_rule μ) (expect_rule ν) hm

theorem recovery_by_inversion [∀ i, Fintype (X i)] (model : Model R I X) (μ ν : Law R)
    (left : hasLeftInverse model)
    (obs : ∀ x, observedLaw model μ x = observedLaw model ν x) :
    ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a := by
  exact inverse model left (expect_rule μ) (expect_rule ν) obs

theorem fresh_draws_equal_means (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (once : ∀ r, degree model r ≤ 1) (g : Point R)
    (mean : ∀ r, (g r : ℝ) = marginalMoment (marginal r) 1) :
    ∀ x, observedLaw model μ x = observation model x g := by
  have e : Rule (fun f : Point R → ℝ => f g) := by
    intro J _ w f _
    rfl
  apply forward model (K := fun f => f g) (expect_rule μ) e
  intro a ha
  change moment μ a = monoTerm a g
  rw [indep]
  unfold monoTerm
  apply prod_congr rfl
  intro r _
  have low := (ha r).trans (once r)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp low with h|h
  · simp [h,marginalMoment]
  rw [h,pow_one,mean]

end

end ReticulationMoments.Proof
