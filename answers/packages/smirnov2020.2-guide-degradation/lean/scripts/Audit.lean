module
public meta import Lean.Elab.Command
import all GuideDegradation.Caterpillar
import all GuideDegradation.Defs
import all GuideDegradation.Four
import all GuideDegradation.FourDefs
import all GuideDegradation.Iteration
import all GuideDegradation.Merging
import all GuideDegradation.Rooting
import all GuideDegradation.Main
import all GuideDegradation.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`GuideDegradation.Caterpillar, `GuideDegradation.Defs, `GuideDegradation.Four, `GuideDegradation.FourDefs, `GuideDegradation.Iteration, `GuideDegradation.Merging, `GuideDegradation.Rooting, `GuideDegradation.Main, `GuideDegradation.Solution]
  let required : List Name := [`GuideDegradationChallenge.rootSides_sdiff, `GuideDegradationChallenge.edgeLoss_formula, `GuideDegradationChallenge.attachment_distance, `GuideDegradationChallenge.merger_diameter, `GuideDegradationChallenge.merge_restrict_left, `GuideDegradationChallenge.merge_restrict_right, `GuideDegradationChallenge.candidates_card, `GuideDegradationChallenge.binary_degradation_bound, `GuideDegradationChallenge.merge_centroid, `GuideDegradationChallenge.catEdges_hierarchy, `GuideDegradationChallenge.catEdges_card, `GuideDegradationChallenge.caterpillar_distance, `GuideDegradationChallenge.sharp_degradation, `GuideDegradationChallenge.centroid_step_singleton, `GuideDegradationChallenge.persistent_fixed_guide, `GuideDegradationChallenge.caterpillar_iterations, `GuideDegradationChallenge.extremalSequence_valid, `GuideDegradationChallenge.segment_size, `GuideDegradationChallenge.spine_size, `GuideDegradationChallenge.segment_is_block, `GuideDegradationChallenge.forced_centroids, `GuideDegradationChallenge.block_traces, `GuideDegradationChallenge.no_blending, `GuideDegradationChallenge.no_shared_split, `GuideDegradationChallenge.full_loss, `GuideDegradationChallenge.guide_selected, `GuideDegradationChallenge.block_run_valid, `GuideDegradationChallenge.complete_degradation]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
