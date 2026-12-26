module
public meta import Lean.Elab.Command
import all PriorRegion.Defs
import all PriorRegion.Moments
import all PriorRegion.Posterior
import all PriorRegion.Unbounded
import all PriorRegion.Coordinates
import all PriorRegion.Solution

open Lean Elab Command
namespace PriorAudit
meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def selected : List Name := [
  ``PriorRegion.mix_endpoints,
  ``PriorRegionChallenge.mix_endpoints,
  ``PriorRegion.mix_interval,
  ``PriorRegionChallenge.mix_interval,
  ``PriorRegion.chord_left,
  ``PriorRegionChallenge.chord_left,
  ``PriorRegion.chord_right,
  ``PriorRegionChallenge.chord_right,
  ``PriorRegion.convex_below_chord,
  ``PriorRegionChallenge.convex_below_chord,
  ``PriorRegion.chord_affine,
  ``PriorRegionChallenge.chord_affine,
  ``PriorRegion.integral_moment_bounds,
  ``PriorRegionChallenge.integral_moment_bounds,
  ``PriorRegion.two_atom_of_strip,
  ``PriorRegionChallenge.two_atom_of_strip,
  ``PriorRegion.two_atom_moment_iff,
  ``PriorRegionChallenge.two_atom_moment_iff,
  ``PriorRegion.power_moment_iff,
  ``PriorRegionChallenge.power_moment_iff,
  ``PriorRegion.normalize_homogeneous,
  ``PriorRegionChallenge.normalize_homogeneous,
  ``PriorRegion.normalize_to_odds,
  ``PriorRegionChallenge.normalize_to_odds,
  ``PriorRegion.posterior_odds,
  ``PriorRegionChallenge.posterior_odds,
  ``PriorRegion.corrected_topology_odds,
  ``PriorRegionChallenge.corrected_topology_odds,
  ``PriorRegion.posterior_valid,
  ``PriorRegionChallenge.posterior_valid,
  ``PriorRegion.integral_tilt,
  ``PriorRegionChallenge.integral_tilt,
  ``PriorRegion.tilt_probability,
  ``PriorRegionChallenge.tilt_probability,
  ``PriorRegion.tilt_support,
  ``PriorRegionChallenge.tilt_support,
  ``PriorRegion.integrable_tilt,
  ``PriorRegionChallenge.integrable_tilt,
  ``PriorRegion.bayes_moments,
  ``PriorRegionChallenge.bayes_moments,
  ``PriorRegion.prior_region_necessity,
  ``PriorRegionChallenge.prior_region_necessity,
  ``PriorRegion.inverse_bayes_two_atoms,
  ``PriorRegionChallenge.inverse_bayes_two_atoms,
  ``PriorRegion.inverse_prior_weights,
  ``PriorRegionChallenge.inverse_prior_weights,
  ``PriorRegion.power_change_of_coordinates,
  ``PriorRegionChallenge.power_change_of_coordinates,
  ``PriorRegion.likelihood_factor,
  ``PriorRegionChallenge.likelihood_factor,
  ``PriorRegion.likelihood_positive,
  ``PriorRegionChallenge.likelihood_positive,
  ``PriorRegion.msc_likelihood_identity,
  ``PriorRegionChallenge.msc_likelihood_identity,
  ``PriorRegion.likelihood_le_one,
  ``PriorRegionChallenge.likelihood_le_one,
  ``PriorRegion.msc_odds_parameter,
  ``PriorRegionChallenge.msc_odds_parameter,
  ``PriorRegion.ordered_posteriors,
  ``PriorRegionChallenge.ordered_posteriors,
  ``PriorRegion.power_chord_lower,
  ``PriorRegionChallenge.power_chord_lower,
  ``PriorRegion.unbounded_two_atom_exists,
  ``PriorRegionChallenge.unbounded_two_atom_exists,
  ``PriorRegion.positive_two_atom_exists,
  ``PriorRegionChallenge.positive_two_atom_exists,
  ``PriorRegion.unbounded_moment_iff,
  ``PriorRegionChallenge.unbounded_moment_iff,
  ``PriorRegion.unbounded_integral_region,
  ``PriorRegionChallenge.unbounded_integral_region,
  ``PriorRegion.posterior_uniform,
  ``PriorRegionChallenge.posterior_uniform,
  ``PriorRegion.posterior_tied_top,
  ``PriorRegionChallenge.posterior_tied_top,
  ``PriorRegion.posterior_tied_bottom,
  ``PriorRegionChallenge.posterior_tied_bottom,
  ``PriorRegion.oddsCoordinate_ge_one,
  ``PriorRegionChallenge.oddsCoordinate_ge_one,
  ``PriorRegion.oddsCoordinate_gt_one,
  ``PriorRegionChallenge.oddsCoordinate_gt_one,
  ``PriorRegion.branchCoordinate_nonneg,
  ``PriorRegionChallenge.branchCoordinate_nonneg,
  ``PriorRegion.branchCoordinate_pos,
  ``PriorRegionChallenge.branchCoordinate_pos,
  ``PriorRegion.branchCoordinate_inverse,
  ``PriorRegionChallenge.branchCoordinate_inverse,
  ``PriorRegion.branchCoordinate_interval,
  ``PriorRegionChallenge.branchCoordinate_interval,
  ``PriorRegion.strict_mean_gt_one,
  ``PriorRegionChallenge.strict_mean_gt_one,
  ``PriorRegion.positive_integral_region,
  ``PriorRegionChallenge.positive_integral_region,
  ``PriorRegion.positive_tied_top_attainment,
  ``PriorRegionChallenge.positive_tied_top_attainment,
  ``PriorRegion.positive_tied_bottom_attainment,
  ``PriorRegionChallenge.positive_tied_bottom_attainment,
  ``PriorRegion.posterior_injective,
  ``PriorRegionChallenge.posterior_injective,
  ``PriorRegion.point_prior_iff,
  ``PriorRegionChallenge.point_prior_iff
]
elab "#auditPrior" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`PriorRegion).isPrefixOf m && m != `PriorRegion.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all (allowed.contains ·) do
          throwError m!"Forbidden axiom dependency for {c}: {axs}"
        checked := checked.insert c
  for n in selected do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Forbidden axiom dependency for {n}: {axs}"
    let names := ", ".intercalate (axs.toList.map toString)
    logInfo s!"'{n}' depends on axioms: [{names}]"
  logInfo s!"Enforced axiom allowlist for {checked.size} library declarations and {selected.length} selected targets."
end PriorAudit
#auditPrior
