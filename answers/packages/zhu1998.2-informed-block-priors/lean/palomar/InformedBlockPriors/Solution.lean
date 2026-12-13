import InformedBlockPriors.Defs

namespace InformedBlockPriorsChallenge

open InformedBlockPriors

theorem count_recurrence_exact {α : Type} [Fintype α] [DecidableEq α]
    (training : List (Likelihood α)) (c : Counts α) :
    coefficient training c = directCoefficient training c := by
  sorry

theorem dirichlet_moment_shift {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (hShape : ∀ z, 0 < shape z) (c : Counts α) (z : α) :
    moment shape (increment c z) =
      moment shape c * (shape z + (c z : ℚ)) / ((∑ u, shape u) + countTotal c) := by
  sorry

theorem training_predictive_exact {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (hShape : ∀ z, 0 < shape z)
    (training : List (Likelihood α))
    (hLikelihood : ∀ ell ∈ training, (∀ u, 0 ≤ ell u) ∧ ∃ u, 0 < ell u) (z : α) :
    predictivePrior shape training z = assignmentPrior shape training z := by
  sorry

theorem observed_classes_shrink {α : Type} [Fintype α] [DecidableEq α]
    (shape : α → ℚ) (hShape : ∀ z, 0 < shape z) (training : List α) (z : α) :
    predictivePrior shape (training.map oneHot) z =
      (shape z + (countSum training z : ℚ)) / ((∑ u, shape u) + training.length) := by
  sorry

theorem observed_blocks_factor {κ ψ : Type} [Fintype κ] [DecidableEq κ] [Fintype ψ] [DecidableEq ψ]
    (shape : κ × ψ → ℚ) (hShape : ∀ z, 0 < shape z)
    (training : List (κ × Likelihood ψ))
    (hLikelihood : ∀ z ∈ training, (∀ m, 0 ≤ z.2 m) ∧ ∃ m, 0 < z.2 m) (k : κ) (m : ψ) :
    predictivePrior shape (liftBlocks training) (k,m) = blockwisePrior shape training k m := by
  sorry

theorem conditional_brier_identity {α : Type} [Fintype α]
    (law : α → ℚ) (hTotal : ∑ a, law a = 1) (event : α → Bool) (q : ℚ) :
    brierRisk law event q - brierRisk law event (eventProbability law event) =
      (q - eventProbability law event)^2 := by
  sorry

theorem conditional_decision_identity {α : Type} [Fintype α] [DecidableEq α]
    (law : α → ℚ) (informed alternate : α) :
    decisionRisk law alternate - decisionRisk law informed = law informed - law alternate := by
  sorry

theorem fixture_strict_improvements :
    (fixtureDiscreteRisk fixtureLearned = 917/1280) ∧
    fixtureDiscreteRisk fixtureLearned < fixtureDiscreteRisk fixtureUniform ∧
    fixtureBrierRisk fixtureLearned < fixtureBrierRisk fixtureUniform ∧
    ∀ z : InformedBlockPriors.Class, fixtureDiscreteRisk fixtureLearned < fixtureDiscreteRisk (oneHot z) ∧
      fixtureBrierRisk fixtureLearned < fixtureBrierRisk (oneHot z) := by
  sorry

end InformedBlockPriorsChallenge
