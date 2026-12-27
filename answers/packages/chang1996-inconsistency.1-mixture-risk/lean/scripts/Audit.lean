module
public meta import Lean.Elab.Command
import all MixtureRisk.Bound
import all MixtureRisk.Check
import all MixtureRisk.Contrast
import all MixtureRisk.Defs
import all MixtureRisk.Distance
import all MixtureRisk.Failure
import all MixtureRisk.Gain
import all MixtureRisk.Generate
import all MixtureRisk.Generating
import all MixtureRisk.Geometry
import all MixtureRisk.Hits
import all MixtureRisk.Interval
import all MixtureRisk.Kernel
import all MixtureRisk.Margin
import all MixtureRisk.Moments
import all MixtureRisk.Numbers
import all MixtureRisk.Order
import all MixtureRisk.Projection
import all MixtureRisk.Push
import all MixtureRisk.Radius
import all MixtureRisk.Rates
import all MixtureRisk.Robust
import all MixtureRisk.Separation
import all MixtureRisk.Smooth
import all MixtureRisk.Star
import all MixtureRisk.Window
import all MixtureRisk.Zones
import all MixtureRisk.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`MixtureRisk.Bound, `MixtureRisk.Check, `MixtureRisk.Contrast, `MixtureRisk.Defs, `MixtureRisk.Distance, `MixtureRisk.Failure, `MixtureRisk.Gain, `MixtureRisk.Generate, `MixtureRisk.Generating, `MixtureRisk.Geometry, `MixtureRisk.Hits, `MixtureRisk.Interval, `MixtureRisk.Kernel, `MixtureRisk.Margin, `MixtureRisk.Moments, `MixtureRisk.Numbers, `MixtureRisk.Order, `MixtureRisk.Projection, `MixtureRisk.Push, `MixtureRisk.Radius, `MixtureRisk.Rates, `MixtureRisk.Robust, `MixtureRisk.Separation, `MixtureRisk.Smooth, `MixtureRisk.Star, `MixtureRisk.Window, `MixtureRisk.Zones, `MixtureRisk.Solution]
  let required : List Name := [`MixtureRiskChallenge.alphabet_pos, `MixtureRiskChallenge.row_law, `MixtureRiskChallenge.row_pos, `MixtureRiskChallenge.factor_pos, `MixtureRiskChallenge.overlap, `MixtureRiskChallenge.cov_sum, `MixtureRiskChallenge.positive_cov, `MixtureRiskChallenge.centered, `MixtureRiskChallenge.expand_star, `MixtureRiskChallenge.rate_interval, `MixtureRiskChallenge.rate_cov, `MixtureRiskChallenge.pairing, `MixtureRiskChallenge.strict_distance, `MixtureRiskChallenge.exchange, `MixtureRiskChallenge.continuous_distance, `MixtureRiskChallenge.sorting, `MixtureRiskChallenge.thresholds, `MixtureRiskChallenge.factorize, `MixtureRiskChallenge.project, `MixtureRiskChallenge.split_bound, `MixtureRiskChallenge.gain, `MixtureRiskChallenge.improve, `MixtureRiskChallenge.transport, `MixtureRiskChallenge.eventual_mass, `MixtureRiskChallenge.lift_law, `MixtureRiskChallenge.lift_score, `MixtureRiskChallenge.lift_lower, `MixtureRiskChallenge.cushion, `MixtureRiskChallenge.positive_radius, `MixtureRiskChallenge.smoothed, `MixtureRiskChallenge.diag_bound, `MixtureRiskChallenge.star_law, `MixtureRiskChallenge.star_marginals, `MixtureRiskChallenge.quartet_mass, `MixtureRiskChallenge.diagonal_lower, `MixtureRiskChallenge.expected_excess, `MixtureRiskChallenge.competitor, `MixtureRiskChallenge.candidate, `MixtureRiskChallenge.retain, `MixtureRiskChallenge.minimum, `MixtureRiskChallenge.neighborhood, `MixtureRiskChallenge.change_split, `MixtureRiskChallenge.mixed_law, `MixtureRiskChallenge.bounds, `MixtureRiskChallenge.short_edges, `MixtureRiskChallenge.failure, `MixtureRiskChallenge.boundary, `MixtureRiskChallenge.falling, `MixtureRiskChallenge.mixture_region, `MixtureRiskChallenge.model_inclusion, `MixtureRiskChallenge.project_metric, `MixtureRiskChallenge.contrast_bound, `MixtureRiskChallenge.residual_gap, `MixtureRiskChallenge.packing, `MixtureRiskChallenge.tail_test, `MixtureRiskChallenge.first_last, `MixtureRiskChallenge.integrated, `MixtureRiskChallenge.numerical_mean, `MixtureRiskChallenge.second_moment, `MixtureRiskChallenge.numerical_bounds, `MixtureRiskChallenge.certificate]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
