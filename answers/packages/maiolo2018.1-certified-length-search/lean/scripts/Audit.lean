import PIPLength.Solution

#print axioms PIPLength.jc_convolution
#print axioms PIPLength.root_pair_closed
#print axioms PIPLength.singleton_closed
#print axioms PIPLength.visible_intensity
#print axioms PIPLength.positive_rate_realization
#print axioms PIPLength.canonical_parameters
#print axioms PIPLength.canonical_intensities
#print axioms PIPLength.canonical_positive_model
#print axioms PIPLength.prescribed_ratio_parameters
#print axioms PIPLength.prescribed_ratio_intensities
#print axioms PIPLength.prescribed_ratio_unbounded
#print axioms PIPLength.GridPath.matching
#print axioms PIPLength.GridPath.columns_add_pairs
#print axioms PIPLength.GridPath.raw_factorization
#print axioms PIPLength.GridPath.square_score
#print axioms PIPLength.completionPath_data
#print axioms PIPLength.endpointPath_data
#print axioms PIPLength.endpoint_forces_singleton
#print axioms PIPLength.identities_classification
#print axioms PIPLength.matching_score_factorization
#print axioms PIPLength.exact_length_profile
#print axioms PIPLength.exact_grid_path_profile
#print axioms PIPLength.profile_three
#print axioms PIPLength.three_not_unimodal
#print axioms PIPLength.three_global_peak
#print axioms PIPLength.first_drop_ratio
#print axioms PIPLength.first_drop_unbounded
#print axioms PIPLength.no_fixed_patience
#print axioms PIPLength.hidden_peak_unique
#print axioms PIPLength.rawBest_exact
#print axioms PIPLength.Alignment.lengths_le_columns
#print axioms PIPLength.Alignment.suffix_bound
#print axioms PIPLength.frontier_covers_all_longer
#print axioms PIPLength.global_stopping_certificate
#print axioms PIPLength.strict_stopping_certificate
#print axioms PIPLength.frontier_expansion
#print axioms PIPLength.maxZero_group_by
#print axioms PIPLength.frontier_grouping
#print axioms PIPLength.frontier_scan
#print axioms PIPLength.forward_scan_stopping_certificate
open Lean Elab Command

elab "#auditPIPLength" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`PIPLength).isPrefixOf moduleName && moduleName != `PIPLength.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditPIPLength
