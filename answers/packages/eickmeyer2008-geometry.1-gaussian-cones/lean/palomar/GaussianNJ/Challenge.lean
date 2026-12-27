module

public import GaussianNJ.Defs

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace GaussianNJ

open scoped BigOperators

theorem qScore_apply {α : Type*} [Fintype α] (a b : α) (d : Distances α) :
    qScore a b d = ((Fintype.card α : ℝ) - 2) * d (a,b) -
      (∑ c, d (a,c)) - (∑ c, d (b,c)) := by
  sorry

theorem reduce_apply {α : Type*} (a b : α) (d : Distances α)
    (u v : Reduced α a b) :
    reduce a b d (u,v) =
      match u,v with
      | none, none => 0
      | some c, some e => d (c.val,e.val)
      | some c, none | none, some c => (d (a,c.val) + d (b,c.val) - d (a,b)) / 2 := by
  sorry

theorem four_taxon_complement_tie (d : Distances (Fin 4))
    (hdiag : ∀ a, d (a,a) = 0) (hsym : ∀ a b, d (a,b) = d (b,a)) :
    qScore 0 1 d = qScore 2 3 d := by
  sorry

theorem choiceCell_exists_unique {ι X : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (score : ι → X →L[ℝ] ℝ) (x : X) :
    ∃! i, x ∈ choiceCell score i := by
  sorry

theorem choiceCell_pairwiseDisjoint {ι X : Type*} [LinearOrder ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (score : ι → X →L[ℝ] ℝ) :
    Pairwise (fun i j => Disjoint (choiceCell score i) (choiceCell score j)) := by
  sorry

theorem choiceCell_measurable {ι X : Type*} [Countable ι] [LinearOrder ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (score : ι → X →L[ℝ] ℝ) (i : ι) : MeasurableSet (choiceCell score i) := by
  sorry

theorem event_measurable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [DecidableEq T]
    (tree : DecisionTree X T) (output : T) : MeasurableSet (event tree output) := by
  sorry

theorem event_exists_unique {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [DecidableEq T] (tree : DecisionTree X T) (x : X) :
    ∃! output, x ∈ event tree output := by
  sorry

theorem history_probability {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [DecidableEq T]
    (tree : DecisionTree X T) (μ : Measure X) (prior : Set X) (hp : MeasurableSet prior)
    (output : T) :
    μ (prior ∩ event tree output) = historyMass μ tree prior output := by
  sorry

theorem gaussian_distinct_score_tie_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    (center : EuclideanSpace ℝ ι) (covariance : Matrix ι ι ℝ) (hpd : covariance.PosDef)
    (f g : EuclideanSpace ℝ ι →L[ℝ] ℝ) (hne : f ≠ g) :
    (multivariateGaussian center covariance) {x | f x = g x} = 0 := by
  sorry

theorem gaussian_strict_to_weak {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Countable ρ] [LinearOrder ρ] (center : EuclideanSpace ℝ ι) (covariance : Matrix ι ι ℝ)
    (hpd : covariance.PosDef) (scores : ρ → EuclideanSpace ℝ ι →L[ℝ] ℝ) (i : ρ)
    (h : ∀ j < i, scores i ≠ scores j) :
    choiceCell scores i =ᵐ[multivariateGaussian center covariance] {x | ∀ j, scores i x ≤ scores j x} := by
  sorry

end GaussianNJ
