module

public meta import Lean.Elab.Command
import all QuartetReplication.Calibration
import all QuartetReplication.Defs
import all QuartetReplication.Moments
import all QuartetReplication.Stems
import all QuartetReplication.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkedTargets : List Name := [
    `QuartetReplicationChallenge.energy_nonneg,
    `QuartetReplicationChallenge.weighted_square_le,
    `QuartetReplicationChallenge.weighted_gap_identity,
    `QuartetReplicationChallenge.weighted_square_lt,
    `QuartetReplicationChallenge.weighted_energy_le,
    `QuartetReplicationChallenge.weighted_energy_lt,
    `QuartetReplicationChallenge.weighted_mean,
    `QuartetReplicationChallenge.mixture_energy,
    `QuartetReplicationChallenge.mixture_lower,
    `QuartetReplicationChallenge.uniform_near_maximum,
    `QuartetReplicationChallenge.equal_weight_ratio,
    `QuartetReplicationChallenge.inflation_bounds,
    `QuartetReplicationChallenge.kingmanMGF_closed,
    `QuartetReplicationChallenge.kingmanMGF_lt_three,
    `QuartetReplicationChallenge.kingmanMGF_nonneg,
    `QuartetReplicationChallenge.conditional_survival_bound,
    `QuartetReplicationChallenge.finite_stem_tail,
    `QuartetReplicationChallenge.four_stems,
    `QuartetReplicationChallenge.explicit_stem_length,
    `QuartetReplicationChallenge.quartet_card,
    `QuartetReplicationChallenge.quartet_disjoint,
    `QuartetReplicationChallenge.prune_graft,
    `QuartetReplicationChallenge.product_success_lower,
    `QuartetReplicationChallenge.stemSuccess_bounds,
    `QuartetReplicationChallenge.four_stem_weighted_bounds,
    `QuartetReplicationChallenge.mixture_mass_nonneg,
    `QuartetReplicationChallenge.mixture_mass_one,
    `QuartetReplicationChallenge.mixture_coordinate_energy,
    `QuartetReplicationChallenge.mixture_coordinate_mean,
    `QuartetReplicationChallenge.test_mixture_error,
    `QuartetReplicationChallenge.simultaneous_coupling,
    `QuartetReplicationChallenge.replicated_log_score,
    `QuartetReplicationChallenge.replicated_contrast,
    `QuartetReplicationChallenge.effective_replication_bound]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`QuartetReplication).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in checkedTargets do
    unless seen.contains target do throwError m!"Missing solution target {target}"
  logInfo m!"Checked {seen.size} declarations, including {checkedTargets.length} targets."
