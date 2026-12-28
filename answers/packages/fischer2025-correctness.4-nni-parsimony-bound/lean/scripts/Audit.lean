import NNIParsimony.Solution

/-! Target and proof-library dependency audit. -/

#print axioms NNIParsimonyChallenge.tree_profile
#print axioms NNIParsimonyChallenge.fib_as_path
#print axioms NNIParsimonyChallenge.path_coeff
#print axioms NNIParsimonyChallenge.path_ratio
#print axioms NNIParsimonyChallenge.path_coeff_increasing
#print axioms NNIParsimonyChallenge.path_coeff_boundary_decreasing
#print axioms NNIParsimonyChallenge.path_join
#print axioms NNIParsimonyChallenge.forest_gap_lower
#print axioms NNIParsimonyChallenge.forest_coeff_increasing
#print axioms NNIParsimonyChallenge.nni_gap_paths
#print axioms NNIParsimonyChallenge.nni_gap_coefficient
#print axioms NNIParsimonyChallenge.nni_gap_one
#print axioms NNIParsimonyChallenge.nni_positive
#print axioms NNIParsimonyChallenge.nni_positive_with_singletons
#print axioms NNIParsimonyChallenge.sharp_family_size
#print axioms NNIParsimonyChallenge.sharp_family_negative
#print axioms NNIParsimonyChallenge.path_support
#print axioms NNIParsimonyChallenge.forest_support
#print axioms NNIParsimonyChallenge.nni_cumulative_gap
#print axioms NNIParsimonyChallenge.nni_cumulative_nonnegative
#print axioms NNIParsimonyChallenge.nni_cumulative_criterion
#print axioms NNIParsimonyChallenge.nni_cumulative_tie_iff
#print axioms NNIParsimonyChallenge.nni_cumulative_positive
#print axioms NNIParsimonyChallenge.nni_cumulative_one
#print axioms NNIParsimonyChallenge.cumulative_sharp_family_size
#print axioms NNIParsimonyChallenge.cumulative_sharp_family_tie
#print axioms NNIParsimonyChallenge.tree_score_generating
#print axioms NNIParsimonyChallenge.tree_score_equidistributed
#print axioms NNIParsimonyChallenge.finite_cumulative_gap_bound
#print axioms NNIParsimonyChallenge.finite_cumulative_eq_zero_iff
#print axioms NNIParsimonyChallenge.global_cumulative_gap_bound
#print axioms NNIParsimonyChallenge.global_cumulative_nonnegative
#print axioms NNIParsimonyChallenge.global_cumulative_eq_zero_iff
#print axioms NNIParsimonyChallenge.weight_layer_decomposition
#print axioms NNIParsimonyChallenge.finite_weighted_decomposition
#print axioms NNIParsimonyChallenge.global_weighted_nonnegative
#print axioms NNIParsimonyChallenge.global_weighted_eq_zero_iff
#print axioms NNIParsimonyChallenge.spine_profile_difference
#print axioms NNIParsimonyChallenge.endpoint_correlation_formula
#print axioms NNIParsimonyChallenge.endpoint_cumulative_formula
#print axioms NNIParsimonyChallenge.path_separator
#print axioms NNIParsimonyChallenge.forest_separated_upper
#print axioms NNIParsimonyChallenge.forest_separated_strict
#print axioms NNIParsimonyChallenge.endpoint_cumulative_upper
#print axioms NNIParsimonyChallenge.correlation_span_leaves
#print axioms NNIParsimonyChallenge.endpoint_cherry_leaf_threshold
#print axioms NNIParsimonyChallenge.endpoint_sharp_family_size
#print axioms NNIParsimonyChallenge.endpoint_sharp_family_tie

open Lean Elab Command

elab "#auditNNIParsimony" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`NNIParsimony).isPrefixOf moduleName && moduleName != `NNIParsimony.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditNNIParsimony
