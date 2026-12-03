import ReticulationMoments.Defs

open scoped BigOperators
open MeasureTheory ReticulationMoments

namespace ReticulationMomentsChallenge

variable {R I : Type} {X : I → Type}
variable [Fintype R] [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

theorem rectangular_moments_suffice (model : Model R I X) (μ ν : Law R)
    (hm : ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a) :
    ∀ x, observedLaw model μ x = observedLaw model ν x := by
  sorry

theorem rectangular_moments_recover (model : Model R I X) (μ ν : Law R)
    (normal : normalized model) (left : hasLeftInverse model)
    (obs : ∀ x, observedLaw model μ x = observedLaw model ν x) :
    ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a := by
  sorry

theorem fresh_draws_equal_means (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (once : ∀ r, degree model r ≤ 1) (g : Point R)
    (mean : ∀ r, (g r : ℝ) = marginalMoment (marginal r) 1) :
    ∀ x, observedLaw model μ x = observation model x g := by
  sorry

theorem gaussian_grid_exists (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (full : ∀ r, FullSupport (marginal r)) :
    ∃ (nodes : (r : R) → Fin (atomCount model r) → Probability)
      (weight : (r : R) → Fin (atomCount model r) → ℝ),
      (∀ r j, 0 < weight r j) ∧ (∀ r, ∑ j : Fin (atomCount model r), weight r j = 1) ∧
      ∀ x, observedLaw model μ x = gridObservation model nodes weight x := by
  sorry

theorem joint_atom_lower_bound (model : Model R I X) (μ : Law R) (full : FullSupport μ)
    (normal : normalized model) (left : hasLeftInverse model) {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ) (pos : ∀ j, 0 < weight j)
    (mass : ∑ j : Fin k, weight j = 1)
    (obs : ∀ x, observedLaw model μ x = finiteObservation model nodes weight x) :
    (∏ r : R, atomCount model r) ≤ k := by
  sorry

theorem two_site_tv {A B : Type} [Fintype A] [Fintype B]
    (ν : ProbabilityMeasure Probability) (p : Bool → A → ℝ) (q : Bool → B → ℝ) :
    tv (fun x : A × B => twoSiteLaw ν p q x.1 x.2)
       (fun x : A × B => fixedTwoSiteLaw (marginalMoment ν 1) p q x.1 x.2)
       = 2 * (marginalMoment ν 2 - (marginalMoment ν 1)^2) *
          tv (p false) (p true) * tv (q false) (q true) := by
  sorry

theorem eliminate_one {κ : R → Type} [∀ r, Fintype (κ r)] (r : R)
    (weight : (t : R) → κ t → ℝ) (inside : ((t : R) → κ t) → ℝ)
    (outside : Rest κ r → ℝ) :
    (∑ x : ((t : R) → κ t),
      (∏ t : R, weight t (x t)) * inside x * outside (fun t => x t.val)) =
    ∑ y : Rest κ r, (∏ t : {t : R // t ≠ r}, weight t.val (y t)) * outside y *
      (∑ v : κ r, weight r v * inside (fill r v y)) := by
  sorry

end ReticulationMomentsChallenge
