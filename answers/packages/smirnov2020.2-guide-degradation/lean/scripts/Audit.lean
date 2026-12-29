import Lean.Elab.Command
import GuideDegradation.Defs
import GuideDegradation.Rooting
import GuideDegradation.Merging
import GuideDegradation.Caterpillar
import GuideDegradation.Iteration
import GuideDegradation.Main
import GuideDegradation.Solution

/- Audit local transitive axiom dependencies. -/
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
  let mut count : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`GuideDegradation).isPrefixOf m && m != `GuideDegradation.Challenge then
      for n in data.constNames do
        let axs ← liftCoreM <| collectAxioms n
        unless axs.all allowed.contains do
          throwError m!"Nonstandard axioms in {n}: {axs}"
        count := count + 1
  unless count > 0 do throwError "No local declarations were audited"
  logInfo m!"Audited {count} library/Solution declarations; standard axioms only."

#audit_library
