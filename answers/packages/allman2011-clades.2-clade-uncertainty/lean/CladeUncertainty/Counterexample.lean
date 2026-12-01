import CladeUncertainty.Defs

set_option maxRecDepth 10000

namespace CladeUncertainty

/-- All twelve displayed objects are actual rooted binary four-taxon
caterpillars; no arbitrary Bernoulli observation vectors are used. -/
theorem examples_are_trees :
    (∀ i s, IsCaterpillar4 (leftSample i s)) ∧
      (∀ i s, IsCaterpillar4 (rightSample i s)) := by
  unfold IsCaterpillar4
  decide +kernel

/-- Equality holds for every possible clade. Trivial singleton/full clades
are deterministically present in the complete trees in both distributions. -/
theorem identical_clade_marginals :
    ∀ D : Finset (Fin 4), cladeCount leftSample D = cladeCount rightSample D := by
  decide +kernel

theorem example_zero_means :
    (∑ i, ∑ s : Bool, exampleScore (leftSample i s)) = 0 ∧
      (∑ i, ∑ s : Bool, exampleScore (rightSample i s)) = 0 := by
  decide +kernel

theorem example_different_second_moments :
    (∑ i, ∑ s : Bool, exampleScore (leftSample i s) ^ 2) = 8 ∧
      (∑ i, ∑ s : Bool, exampleScore (rightSample i s) ^ 2) = 4 := by
  decide +kernel

theorem example_variances : (8 : ℚ) / 6 = 4 / 3 ∧ (4 : ℚ) / 6 = 2 / 3 := by
  norm_num

end CladeUncertainty
