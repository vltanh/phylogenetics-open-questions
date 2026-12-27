module

public import ReticulationMoments.Channel
public import ReticulationMoments.PairDefs

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory ReticulationMoments

namespace ReticulationMomentsChallenge

variable {R I : Type} {X : I → Type}

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem rectangular_moments_suffice (model : Model R I X) (μ ν : Law R)
    (hm : ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a) :
    ∀ x, observedLaw model μ x = observedLaw model ν x := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

theorem rectangular_moments_recover (model : Model R I X) (μ ν : Law R)
    (normal : normalized model) (left : hasLeftInverse model)
    (obs : ∀ x, observedLaw model μ x = observedLaw model ν x) :
    ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem fresh_draws_equal_means (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (once : ∀ r, degree model r ≤ 1) (g : Point R)
    (mean : ∀ r, (g r : ℝ) = marginalMoment (marginal r) 1) :
    ∀ x, observedLaw model μ x = observation model x g := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem gaussian_grid_exists (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (full : ∀ r, FullSupport (marginal r)) :
    ∃ (nodes : (r : R) → Fin (atomCount model r) → Probability)
      (weight : (r : R) → Fin (atomCount model r) → ℝ),
      (∀ r j, 0 < weight r j) ∧ (∀ r, ∑ j : Fin (atomCount model r), weight r j = 1) ∧
      ∀ x, observedLaw model μ x = gridObservation model nodes weight x := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

theorem joint_atom_lower_bound (model : Model R I X) (μ : Law R) (full : FullSupport μ)
    (normal : normalized model) (left : hasLeftInverse model) {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ) (pos : ∀ j, 0 < weight j)
    (mass : ∑ j : Fin k, weight j = 1)
    (obs : ∀ x, observedLaw model μ x = finiteObservation model nodes weight x) :
    (∏ r : R, atomCount model r) ≤ k := by
  sorry

end

theorem two_site_tv {A B : Type} [Fintype A] [Fintype B]
    (ν : ProbabilityMeasure Probability) (p : Bool → A → ℝ) (q : Bool → B → ℝ) :
    tv (fun x : A × B => twoSiteLaw ν p q x.1 x.2)
       (fun x : A × B => fixedTwoSiteLaw (marginalMoment ν 1) p q x.1 x.2)
       = 2 * (marginalMoment ν 2 - (marginalMoment ν 1)^2) *
          tv (p false) (p true) * tv (q false) (q true) := by
  sorry

section

variable [Fintype R] [DecidableEq R]

theorem eliminate_one {κ : R → Type} [∀ r, Fintype (κ r)] (r : R)
    (weight : (t : R) → κ t → ℝ) (inside : ((t : R) → κ t) → ℝ)
    (outside : Rest κ r → ℝ) :
    (∑ x : ((t : R) → κ t),
      (∏ t : R, weight t (x t)) * inside x * outside (fun t => x t.val)) =
    ∑ y : Rest κ r, (∏ t : {t : R // t ≠ r}, weight t.val (y t)) * outside y *
      (∑ v : κ r, weight r v * inside (fill r v y)) := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem recovery_by_inversion [∀ i, Fintype (X i)] (model : Model R I X) (μ ν : Law R)
    (left : hasLeftInverse model)
    (obs : ∀ x, observedLaw model μ x = observedLaw model ν x) :
    ∀ a : R → ℕ, (∀ r, a r ≤ degree model r) → moment μ a = moment ν a := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R] [∀ i, Fintype (X i)]

theorem signed_atom_lower_bound (model : Model R I X) (μ : Law R) (full : FullSupport μ)
    (left : hasLeftInverse model) {k : ℕ}
    (nodes : Fin k → Point R) (weight : Fin k → ℝ)
    (obs : ∀ x, observedLaw model μ x = finiteObservation model nodes weight x) :
    (∏ r : R, atomCount model r) ≤ k := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem distinct_grid (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (full : ∀ r, FullSupport (marginal r)) :
    ∃ (nodes : (r : R) → Fin (atomCount model r) → Probability)
      (weight : (r : R) → Fin (atomCount model r) → ℝ),
      (∀ r, Function.Injective (nodes r)) ∧ (∀ r j, 0 < weight r j) ∧
      (∀ r, ∑ j, weight r j = 1) ∧
      ∀ x, observedLaw model μ x = gridObservation model nodes weight x := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem adaptive_grid (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal) :
    ∃ (n : R → ℕ) (node : (r : R) → Fin (n r) → Probability)
      (w : (r : R) → Fin (n r) → ℝ),
      (∀ r, 0 < n r) ∧ (∀ r, n r ≤ atomCount model r) ∧
      (∀ r, Function.Injective (node r)) ∧ (∀ r j, 0 < w r j) ∧
      (∀ r, ∑ j, w r j = 1) ∧
      ∀ x, observedLaw model μ x =
        ∑ j : ((r : R) → Fin (n r)), (∏ r, w r (j r)) *
          observation model x (fun r => node r (j r)) := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem grid_minimal [∀ i, Fintype (X i)] (model : Model R I X) (left : hasLeftInverse model)
    (n : R → ℕ) (node : (r : R) → Fin (n r) → Probability) (w : (r : R) → Fin (n r) → ℝ)
    (pos : ∀ r, 0 < n r) (lim : ∀ r, n r ≤ atomCount model r)
    (inj : ∀ r, Function.Injective (node r)) (pw : ∀ r i, 0 < w r i)
    {k : ℕ} (nodes : Fin k → Point R) (weight : Fin k → ℝ)
    (obs : ∀ x, (∑ j : ((r : R) → Fin (n r)), (∏ r, w r (j r)) *
          observation model x (fun r => node r (j r))) = finiteObservation model nodes weight x) :
    (∏ r, n r) ≤ k := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem count_bound [∀ i, Fintype (X i)] (m : Model R I X) (normal : normalized m)
    (μ ν : Law R) :
    tv (observedLaw m μ) (observedLaw m ν) ≤ countGap m μ ν := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem count_attained (m : Model R I X) (μ ν : Law R) :
    normalized (reveal m) ∧
      tv (observedLaw (reveal m) μ) (observedLaw (reveal m) ν) = countGap m μ ν := by
  sorry

end

section

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem best_sandwich (m : Model R I X) (x : ∀ i, X i)
    (pos : ∀ i s, 0 ≤ m.emission i (x i) s) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal)
    (once : ∀ r, degree m r ≤ 1) (g : Point R)
    (mean : ∀ r, (g r : ℝ) = marginalMoment (marginal r) 1) :
    bestScore m x g ≤ (∫ h, bestScore m x h ∂(μ : Measure (Point R))) ∧
      (∫ h, bestScore m x h ∂(μ : Measure (Point R))) ≤ observation m x g := by
  sorry

end

theorem pair_comparison (ν : ProbabilityMeasure Probability)
    (mean : marginalMoment ν 1 = 1/2) :
    (∀ x, transfer false x + marginalMoment ν 1 * (transfer true x - transfer false x) =
      pairLaw (5/32) x) ∧
    tv (fun x : (Base × Base) × (Base × Base) => twoSiteLaw ν transfer transfer x.1 x.2)
      (fun x => pairLaw (5/32) x.1 * pairLaw (5/32) x.2) =
      (81/2048) * (marginalMoment ν 2 - 1/4) := by
  sorry

end ReticulationMomentsChallenge
