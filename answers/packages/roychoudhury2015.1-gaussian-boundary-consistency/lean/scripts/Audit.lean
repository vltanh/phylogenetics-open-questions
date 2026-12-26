module

public meta import Lean.Elab.Command
import all GaussianBoundary.Clades
import all GaussianBoundary.Consistency
import all GaussianBoundary.Defs
import all GaussianBoundary.Main
import all GaussianBoundary.Matrix
import all GaussianBoundary.Scalar
import all GaussianBoundary.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkedTargets : List Name := [
    `GaussianBoundaryChallenge.scalar_gap_nonneg,
    `GaussianBoundaryChallenge.scalar_gap_zero_iff,
    `GaussianBoundaryChallenge.sqrt_gap,
    `GaussianBoundaryChallenge.sqrt_deviation,
    `GaussianBoundaryChallenge.eigenvalue_deviation,
    `GaussianBoundaryChallenge.eigenvalue_interval,
    `GaussianBoundaryChallenge.scalar_sublevel_bounds,
    `GaussianBoundaryChallenge.spectral_bound_tendsto,
    `GaussianBoundaryChallenge.stein_spectral,
    `GaussianBoundaryChallenge.stein_nonneg,
    `GaussianBoundaryChallenge.eigenvalue_gap_le,
    `GaussianBoundaryChallenge.sqrt_positive,
    `GaussianBoundaryChallenge.whitened_positive,
    `GaussianBoundaryChallenge.whitened_trace,
    `GaussianBoundaryChallenge.whitened_det,
    `GaussianBoundaryChallenge.quadratic_nonneg,
    `GaussianBoundaryChallenge.excess_decomposition,
    `GaussianBoundaryChallenge.gaussian_excess_nonneg,
    `GaussianBoundaryChallenge.approximate_minimum_exists,
    `GaussianBoundaryChallenge.likelihood_certificate,
    `GaussianBoundaryChallenge.likelihood_eigenvalue_certificate,
    `GaussianBoundaryChallenge.likelihood_eigenvalue_sublevel,
    `GaussianBoundaryChallenge.spectral_entry_bound,
    `GaussianBoundaryChallenge.likelihood_entry_certificate,
    `GaussianBoundaryChallenge.covariance_reconstruction,
    `GaussianBoundaryChallenge.mean_coordinate_bound,
    `GaussianBoundaryChallenge.excess_at_truth_tendsto,
    `GaussianBoundaryChallenge.inverse_tendsto,
    `GaussianBoundaryChallenge.sqrt_tendsto,
    `GaussianBoundaryChallenge.whitened_tendsto,
    `GaussianBoundaryChallenge.covariance_consistency,
    `GaussianBoundaryChallenge.mean_consistency,
    `GaussianBoundaryChallenge.ae_moment_consistency,
    `GaussianBoundaryChallenge.clade_covariance_psd,
    `GaussianBoundaryChallenge.clade_trace,
    `GaussianBoundaryChallenge.weight_le_trace,
    `GaussianBoundaryChallenge.clade_covariance_continuous,
    `GaussianBoundaryChallenge.clade_distance_identity,
    `GaussianBoundaryChallenge.covariance_from_augmented_distance,
    `GaussianBoundaryChallenge.augmented_distance_tendsto,
    `GaussianBoundaryChallenge.clade_cone_closed,
    `GaussianBoundaryChallenge.finite_clade_family_closed,
    `GaussianBoundaryChallenge.eventual_topology]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`GaussianBoundary).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in checkedTargets do
    unless seen.contains target do throwError m!"Missing solution target {target}"
  logInfo m!"Checked {seen.size} declarations, including {checkedTargets.length} targets."
