module

public import ReticulationMoments.Gaussian

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem finite_grid (model : Model R I X) (μ : Law R)
    (nodes : (r : R) → Fin (atomCount model r) → Probability)
    (weight : (r : R) → Fin (atomCount model r) → ℝ)
    (matchGrid : ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) →
      moment μ a = ∏ r, ∑ j, weight r j * (nodes r j : ℝ)^(a r)) :
    ∀ x, observedLaw model μ x = gridObservation model nodes weight x := by
  classical
  let J := (r : R) → Fin (atomCount model r)
  let p : J → Point R := fun j r => nodes r (j r)
  let w : J → ℝ := fun j => ∏ r, weight r (j r)
  apply forward model (expect_rule μ) (eval_rule p w)
  intro a ha
  change moment μ a = _
  rw [matchGrid a ha,Fintype.prod_sum]
  simp only [prod_mul_distrib,evalAt,monoTerm,w,p]
  rfl

theorem distinct_grid (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (full : ∀ r, FullSupport (marginal r)) :
    ∃ (nodes : (r : R) → Fin (atomCount model r) → Probability)
      (weight : (r : R) → Fin (atomCount model r) → ℝ),
      (∀ r, Function.Injective (nodes r)) ∧ (∀ r j, 0 < weight r j) ∧
      (∀ r, ∑ j, weight r j = 1) ∧
      ∀ x, observedLaw model μ x = gridObservation model nodes weight x := by
  choose nodes weight distinct pos mass exactness using
    fun r => gaussian (marginal r) (degree model r / 2) (gram_pd _ (full r))
  refine ⟨nodes,weight,distinct,pos,mass,finite_grid model μ nodes weight ?_⟩
  intro a ha
  rw [indep]
  exact prod_congr rfl fun r _ => exactness r (a r) (by have := ha r; omega)

theorem gaussian_grid_exists (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (full : ∀ r, FullSupport (marginal r)) :
    ∃ (nodes : (r : R) → Fin (atomCount model r) → Probability)
      (weight : (r : R) → Fin (atomCount model r) → ℝ),
      (∀ r j, 0 < weight r j) ∧ (∀ r, ∑ j : Fin (atomCount model r), weight r j = 1) ∧
      ∀ x, observedLaw model μ x = gridObservation model nodes weight x := by
  obtain ⟨p,w,_,hp,hw,h⟩ := distinct_grid model μ marginal indep full
  exact ⟨p,w,hp,hw,h⟩

end

end ReticulationMoments.Proof
