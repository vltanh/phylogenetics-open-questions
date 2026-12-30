import HolderMAP.Main
import HolderMAP.Solution

#print axioms HolderMAP.wordProb_eq_pairProb
#print axioms HolderMAP.pairProb_nonneg
#print axioms HolderMAP.pairProb_two
#print axioms HolderMAP.pairProb_four
#print axioms HolderMAP.pairProb_four_div_two
#print axioms HolderMAP.pairProb_eight_max
#print axioms HolderMAP.pairProb_le_p4
#print axioms HolderMAP.pairProb_le_p2
#print axioms HolderMAP.countWeight_antitone
#print axioms HolderMAP.tilted_profile_le
#print axioms HolderMAP.tilted_profile_eq_iff
#print axioms HolderMAP.unique_global_map
#print axioms HolderMAP.exact_runner_up
#print axioms HolderMAP.reach_distance_le
#print axioms HolderMAP.dataWord_distance
#print axioms HolderMAP.no_common_radius_one
#print axioms HolderMAP.impossible_middle
#print axioms HolderMAP.corners_realizable
#print axioms HolderMAP.exact_realizable_optimum
#print axioms HolderMAP.score_uses_literal_words
#print axioms HolderMAP.joint_profile_le
#print axioms HolderMAP.joint_profile_attained
#print axioms HolderMAP.unique_joint_map
#print axioms HolderMAP.exact_loss_ratio
#print axioms HolderMAP.lossRatio_le_four_div_n
#print axioms HolderMAP.unbounded_realizability_loss
#print axioms HolderMAP.every_above_runner_up_is_unrealizable

open Lean Elab Command

elab "#auditHolderMAP" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`HolderMAP).isPrefixOf moduleName && moduleName != `HolderMAP.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditHolderMAP
