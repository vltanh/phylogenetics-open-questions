module

public import ToleranceParsimony.Defs

@[expose] public section

namespace ToleranceParsimony

theorem example_optimum_score :
    (examplePaths.map (fun path => Score FiveSites path.2)).min? = some 10 := by
  decide +kernel

theorem example_absolute_threshold :
    (exampleOptimumTolerances false).min? = some 1 := by
  decide +kernel

theorem example_relative_threshold :
    (exampleOptimumTolerances true).min? = some (1 / 11 : ℚ) := by
  decide +kernel

end ToleranceParsimony
