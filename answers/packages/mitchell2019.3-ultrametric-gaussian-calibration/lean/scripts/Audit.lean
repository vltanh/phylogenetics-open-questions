module
public meta import Lean.Elab.Command
import all UltrametricGaussian.Defs
import all UltrametricGaussian.Main
import all UltrametricGaussian.Solution

open Lean Elab Command

elab "#audit_ultrametric" : command => do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``UltrametricGaussian.threePoint_contrast,
    ``UltrametricGaussian.gapScore_nonnegative,
    ``UltrametricGaussian.gapScore_translation,
    ``UltrametricGaussian.gapScore_max1,
    ``UltrametricGaussian.gapScore_max2,
    ``UltrametricGaussian.gapScore_max3,
    ``UltrametricGaussian.gapScore_exceed,
    ``UltrametricGaussian.exceed12_disjoint,
    ``UltrametricGaussian.exceed13_disjoint,
    ``UltrametricGaussian.exceed23_disjoint,
    ``UltrametricGaussian.gapScore_tail_partition,
    ``UltrametricGaussian.gapScore_zero_iff,
    ``UltrametricGaussian.qnorm_complete1,
    ``UltrametricGaussian.qnorm_complete2,
    ``UltrametricGaussian.qnorm_complete3,
    ``UltrametricGaussian.clamp_nonnegative,
    ``UltrametricGaussian.clamp_minimizes_square,
    ``UltrametricGaussian.covariance_gram_identity,
    ``UltrametricGaussian.resolved_gap_limit,
    ``UltrametricGaussian.polyhedral_boundary_minimum,
    ``UltrametricGaussian.convex_halfmass,
    ``UltrametricGaussian.finite_cell_transfer,
    ``UltrametricGaussian.finite_grid_envelope,
    ``UltrametricGaussian.confidence_interval_contains,
    ``UltrametricGaussian.confidence_envelope_valid,
    ``UltrametricGaussianChallenge.threePoint_contrast,
    ``UltrametricGaussianChallenge.gapScore_nonnegative,
    ``UltrametricGaussianChallenge.gapScore_translation,
    ``UltrametricGaussianChallenge.gapScore_max1,
    ``UltrametricGaussianChallenge.gapScore_max2,
    ``UltrametricGaussianChallenge.gapScore_max3,
    ``UltrametricGaussianChallenge.gapScore_exceed,
    ``UltrametricGaussianChallenge.exceed12_disjoint,
    ``UltrametricGaussianChallenge.exceed13_disjoint,
    ``UltrametricGaussianChallenge.exceed23_disjoint,
    ``UltrametricGaussianChallenge.gapScore_tail_partition,
    ``UltrametricGaussianChallenge.gapScore_zero_iff,
    ``UltrametricGaussianChallenge.qnorm_complete1,
    ``UltrametricGaussianChallenge.qnorm_complete2,
    ``UltrametricGaussianChallenge.qnorm_complete3,
    ``UltrametricGaussianChallenge.clamp_nonnegative,
    ``UltrametricGaussianChallenge.clamp_minimizes_square,
    ``UltrametricGaussianChallenge.covariance_gram_identity,
    ``UltrametricGaussianChallenge.resolved_gap_limit,
    ``UltrametricGaussianChallenge.polyhedral_boundary_minimum,
    ``UltrametricGaussianChallenge.convex_halfmass,
    ``UltrametricGaussianChallenge.finite_cell_transfer,
    ``UltrametricGaussianChallenge.finite_grid_envelope,
    ``UltrametricGaussianChallenge.confidence_interval_contains,
    ``UltrametricGaussianChallenge.confidence_envelope_valid,
    ``UltrametricGaussian.site_null,
    ``UltrametricGaussian.nearest_count,
    ``UltrametricGaussian.forced_mixture,
    ``UltrametricGaussian.mixture_bound,
    ``UltrametricGaussian.discrete_valid,
    ``UltrametricGaussianChallenge.site_null,
    ``UltrametricGaussianChallenge.nearest_count,
    ``UltrametricGaussianChallenge.forced_mixture,
    ``UltrametricGaussianChallenge.mixture_bound,
    ``UltrametricGaussianChallenge.discrete_valid]
  for target in targets do
    let axioms ← liftCoreM <| collectAxioms target
    if axioms.any (!allowed.contains ·) then
      throwError "Unexpected axioms for {target}: {axioms}"
    logInfo "{target}: {axioms}"

#audit_ultrametric
