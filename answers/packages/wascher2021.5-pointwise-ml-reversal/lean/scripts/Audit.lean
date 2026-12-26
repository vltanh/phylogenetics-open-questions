module

public meta import Lean.Elab.Command
import all PointwiseML.Coalescent
import all PointwiseML.Decision
import all PointwiseML.Defs
import all PointwiseML.JukesCantor
import all PointwiseML.Separation
import all PointwiseML.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkedTargets : List Name := [
    `PointwiseMLChallenge.agreement_polynomial,
    `PointwiseMLChallenge.agreement_positive,
    `PointwiseMLChallenge.agreement_le_one,
    `PointwiseMLChallenge.agreement_retention_bound,
    `PointwiseMLChallenge.agreement_shift_polynomial,
    `PointwiseMLChallenge.agreement_shift_lt,
    `PointwiseMLChallenge.constant_alignment_shift_lt,
    `PointwiseMLChallenge.fidelity_shift,
    `PointwiseMLChallenge.fidelity_strict_range,
    `PointwiseMLChallenge.physical_agreement_retention,
    `PointwiseMLChallenge.late_density_ratio,
    `PointwiseMLChallenge.late_density_strict,
    `PointwiseMLChallenge.compatible_hazard_gap_positive,
    `PointwiseMLChallenge.hazard_gap_identity,
    `PointwiseMLChallenge.compatible_density_ratio,
    `PointwiseMLChallenge.compatible_density_strict,
    `PointwiseMLChallenge.killed_chain_initial,
    `PointwiseMLChallenge.killed_chain_derivatives,
    `PointwiseMLChallenge.killed_chain_unique,
    `PointwiseMLChallenge.cherry_survival_expansion,
    `PointwiseMLChallenge.cherry_survival_lower,
    `PointwiseMLChallenge.compatibility_mass_expansion,
    `PointwiseMLChallenge.compatibility_mass_positive,
    `PointwiseMLChallenge.compatibility_mass_le_one,
    `PointwiseMLChallenge.gene_risk_late_lower,
    `PointwiseMLChallenge.post_root_length_exact,
    `PointwiseMLChallenge.smaller_post_root_bounds,
    `PointwiseMLChallenge.exponential_tail,
    `PointwiseMLChallenge.late_survival_product,
    `PointwiseMLChallenge.ml_error_is_support,
    `PointwiseMLChallenge.integral_strict_of_pointwise,
    `PointwiseMLChallenge.integral_positive_of_pointwise,
    `PointwiseMLChallenge.constant_locus_likelihood_lt,
    `PointwiseMLChallenge.constant_multilocus_likelihood_lt,
    `PointwiseMLChallenge.conditional_locus_failure_bound,
    `PointwiseMLChallenge.physical_locus_failure_bound,
    `PointwiseMLChallenge.locus_failure_bound,
    `PointwiseMLChallenge.product_failure_le_sum,
    `PointwiseMLChallenge.multilocus_failure_bound,
    `PointwiseMLChallenge.ml_error_bound_by_nonconstant,
    `PointwiseMLChallenge.ml_error_zero_on_winning_support,
    `PointwiseMLChallenge.ml_error_lower_on_losing_constant,
    `PointwiseMLChallenge.witness_parameters,
    `PointwiseMLChallenge.witness_sequence_bound,
    `PointwiseMLChallenge.witness_gene_bound,
    `PointwiseMLChallenge.arbitrary_pointwise_separation,
    `PointwiseMLChallenge.witness_older_sequence_bound,
    `PointwiseMLChallenge.arbitrary_risk_crossing]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`PointwiseML).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in checkedTargets do
    unless seen.contains target do throwError m!"Missing solution target {target}"
  logInfo m!"Checked {seen.size} declarations, including {checkedTargets.length} targets."
