module
public meta import Lean.Elab.Command
import all GuideDegradation.Defs
import all GuideDegradation.Rooting
import all GuideDegradation.Merging
import all GuideDegradation.Caterpillar
import all GuideDegradation.Iteration
import all GuideDegradation.Main
import all GuideDegradation.Solution

/- Run only after compilation. This file has not been executed in this draft. -/
#print axioms GuideDegradation.rootSides_sdiff
#print axioms GuideDegradation.edgeLoss_formula
#print axioms GuideDegradation.attachment_distance
#print axioms GuideDegradation.merger_diameter
#print axioms GuideDegradation.merge_restrict_left
#print axioms GuideDegradation.merge_restrict_right
#print axioms GuideDegradation.candidates_card
#print axioms GuideDegradation.binary_degradation_bound
#print axioms GuideDegradation.merge_centroid
#print axioms GuideDegradation.catEdges_hierarchy
#print axioms GuideDegradation.catEdges_card
#print axioms GuideDegradation.caterpillar_distance
#print axioms GuideDegradation.sharp_degradation
#print axioms GuideDegradation.centroid_step_singleton
#print axioms GuideDegradation.persistent_fixed_guide
#print axioms GuideDegradation.caterpillar_iterations
#print axioms GuideDegradation.extremalSequence_valid

open Lean Elab Command

elab "#audit_library" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for m, data in env.header.moduleNames, env.header.moduleData do
    if (`GuideDegradation).isPrefixOf m && m != `GuideDegradation.Challenge then
      for n in data.constNames do
        let axs ← liftCoreM <| collectAxioms n
        unless axs.all allowed.contains do
          throwError m!"Nonstandard axioms in {n}: {axs}"
        count := count + 1
  logInfo m!"Audited {count} library/Solution declarations; standard axioms only."

#audit_library
