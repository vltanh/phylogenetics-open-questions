import Lean.Elab.Command
import CherryCalibration.Main
import CherryCalibration.Solution

#print axioms CherryCalibration.rootProcess_eq
#print axioms CherryCalibration.root_recurrence
#print axioms CherryCalibration.potential_identity
#print axioms CherryCalibration.potential_nonnegative
#print axioms CherryCalibration.one_step_lower
#print axioms CherryCalibration.one_step_upper
#print axioms CherryCalibration.continuation_bounds
#print axioms CherryCalibration.continuation_range
#print axioms CherryCalibration.score_bounds
#print axioms CherryCalibration.survival_interval
#print axioms CherryCalibration.log_length_interval
#print axioms CherryCalibration.width_factor
#print axioms CherryCalibration.log_width
#print axioms CherryCalibration.staggered_bounds
#print axioms CherryCalibration.staggered_mean
#print axioms CherryCalibration.staggered_attains
#print axioms CherryCalibration.staggered_exp_parameters
#print axioms CherryCalibration.confidence_transfer
#print axioms CherryCalibration.balanced_relation
#print axioms CherryCalibration.collision_parameters
#print axioms CherryCalibration.collision_all_samples

open Lean Elab Command

elab "#auditCherryCalibration" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`CherryCalibration).isPrefixOf moduleName && moduleName != `CherryCalibration.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditCherryCalibration
