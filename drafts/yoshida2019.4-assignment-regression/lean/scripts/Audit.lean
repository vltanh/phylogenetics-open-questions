import StiefelRegression.Solution

-- Target dependency report and enforced whole-library audit.
#print axioms StiefelRegressionChallenge.alternating_switch
#print axioms StiefelRegressionChallenge.circuit_iff_loopFree
#print axioms StiefelRegressionChallenge.shifted_weight
#print axioms StiefelRegressionChallenge.circuit_term_shift
#print axioms StiefelRegressionChallenge.lossBound_iff_distance_le
#print axioms StiefelRegressionChallenge.regression_iff_distance
#print axioms StiefelRegressionChallenge.regression_iff_branch
#print axioms StiefelRegressionChallenge.weak_duality
#print axioms StiefelRegressionChallenge.dualCertificate_sound
#print axioms StiefelRegressionChallenge.dualCertificate_iff
#print axioms StiefelRegressionChallenge.indicator_iff_dualCertificate
#print axioms StiefelRegressionChallenge.indicator_iff_circuit
#print axioms StiefelRegressionChallenge.regression_iff_indicator
#print axioms StiefelRegressionChallenge.indicatorRegression_sound
#print axioms StiefelRegressionChallenge.distance_nonneg
#print axioms StiefelRegressionChallenge.row_mem_stiefel
#print axioms StiefelRegressionChallenge.regression_has_finite_bound
#print axioms StiefelRegressionChallenge.selector_assignment_count
#print axioms StiefelRegressionChallenge.alternating_switch_supported
#print axioms StiefelRegressionChallenge.sparse_circuit_iff_loopFree
#print axioms StiefelRegressionChallenge.completion_supported_weight
#print axioms StiefelRegressionChallenge.completion_new_assignment_loses
#print axioms StiefelRegressionChallenge.completion_maximum_iff
#print axioms StiefelRegressionChallenge.completion_locus_iff
#print axioms StiefelRegressionChallenge.finite_sample_completion
#print axioms StiefelRegressionChallenge.sparse_regression_iff_finite
#print axioms StiefelRegressionChallenge.sparse_regression_iff_indicator

open Lean Elab Command

elab "#auditStiefelRegression" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`StiefelRegression).isPrefixOf moduleName && moduleName != `StiefelRegression.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditStiefelRegression
