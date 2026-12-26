import Lean.Elab.Command
import Sunflower.Defs
import Sunflower.Main
import Sunflower.Solution

-- Enforcing target and complete-library audit after the pinned build.
#print axioms Sunflower.block_card
#print axioms Sunflower.a_above
#print axioms Sunflower.block_closed
#print axioms Sunflower.good_card
#print axioms Sunflower.falling_join
#print axioms Sunflower.count_formula
#print axioms Sunflower.used_le
#print axioms Sunflower.excessive_occupancy_zero
#print axioms Sunflower.full_card
#print axioms Sunflower.total_positive
#print axioms Sunflower.probability_formula
#print axioms Sunflower.coefficient_convolution
#print axioms Sunflower.count_by_coefficients
#print axioms Sunflower.zero_color
#print axioms Sunflower.remove_zero_colors
#print axioms Sunflower.one_color_step
#print axioms Sunflower.singleton_petals
#print axioms Sunflower.positive_weight_uses_slots
#print axioms Sunflower.too_many_colors
#print axioms Sunflower.a_one_positive
#print axioms Sunflower.good_positive
#print axioms Sunflower.capacity_iff
#print axioms Sunflower.merge_singles
#print axioms Sunflower.overlap_prevents_uniqueness
#print axioms Sunflower.observation_monotonicity
#print axioms SunflowerChallenge.block_card
#print axioms SunflowerChallenge.a_above
#print axioms SunflowerChallenge.block_closed
#print axioms SunflowerChallenge.good_card
#print axioms SunflowerChallenge.falling_join
#print axioms SunflowerChallenge.count_formula
#print axioms SunflowerChallenge.used_le
#print axioms SunflowerChallenge.excessive_occupancy_zero
#print axioms SunflowerChallenge.full_card
#print axioms SunflowerChallenge.total_positive
#print axioms SunflowerChallenge.probability_formula
#print axioms SunflowerChallenge.coefficient_convolution
#print axioms SunflowerChallenge.count_by_coefficients
#print axioms SunflowerChallenge.zero_color
#print axioms SunflowerChallenge.remove_zero_colors
#print axioms SunflowerChallenge.one_color_step
#print axioms SunflowerChallenge.singleton_petals
#print axioms SunflowerChallenge.positive_weight_uses_slots
#print axioms SunflowerChallenge.too_many_colors
#print axioms SunflowerChallenge.a_one_positive
#print axioms SunflowerChallenge.good_positive
#print axioms SunflowerChallenge.capacity_iff
#print axioms SunflowerChallenge.merge_singles
#print axioms SunflowerChallenge.overlap_prevents_uniqueness
#print axioms SunflowerChallenge.observation_monotonicity

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let modules : List Name := [`Sunflower.Defs,`Sunflower.Main,`Sunflower.Solution]
  let mut checked : Nat := 0
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if modules.contains m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        unless axioms.all allowed.contains do throwError "{c} depends on {axioms}"
        checked := checked+1
  unless checked>0 do throwError "No library declarations audited"
  logInfo m!"Audited {checked} public/private Sunflower declarations."
