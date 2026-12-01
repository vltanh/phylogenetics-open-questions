module
public import ClockLikelihood.Results
@[expose] public section
namespace ClockLikelihoodChallenge
open ClockLikelihood

theorem age_representation (t : EdgeTree) (d : ℝ) :
    t.commonDepth d ↔ ∃ h : HeightTree, h.feasible ∧ h.age = d ∧ h.edges = t := by
  exact ClockLikelihood.age_representation t d

theorem same_likelihood_values (s : Shape) (m : Model) (sites : List (ℕ → Base)) :
    ageValues s m sites = clockValues s m sites := by
  exact ClockLikelihood.same_likelihood_values s m sites

theorem dimension_difference (n : ℕ) (hn : 2 ≤ n) :
    (2*n-3) - (n-1) = n-2 := by
  exact ClockLikelihood.dimension_difference n hn

theorem globin_comparison :
    statistic (-10130.14) (-10132.47) = 4.66 := by
  exact ClockLikelihood.globin_comparison

end ClockLikelihoodChallenge
