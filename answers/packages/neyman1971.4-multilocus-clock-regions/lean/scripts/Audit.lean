module
public meta import Lean.Elab.Command
import all ClockRegions.Block
import all ClockRegions.Blocks
import all ClockRegions.Control
import all ClockRegions.Coverage
import all ClockRegions.Defs
import all ClockRegions.Direction
import all ClockRegions.Experiment
import all ClockRegions.Factor
import all ClockRegions.Grid
import all ClockRegions.Independent
import all ClockRegions.Inverse
import all ClockRegions.Long
import all ClockRegions.Lower
import all ClockRegions.Main
import all ClockRegions.MetricSpaceLaw
import all ClockRegions.Mimic
import all ClockRegions.Moving
import all ClockRegions.Noise
import all ClockRegions.Obstruction
import all ClockRegions.OptimalPair
import all ClockRegions.Patches
import all ClockRegions.Precision
import all ClockRegions.Problem
import all ClockRegions.Product
import all ClockRegions.Rate
import all ClockRegions.Region
import all ClockRegions.Testing
import all ClockRegions.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ClockRegions.Block, `ClockRegions.Blocks, `ClockRegions.Control, `ClockRegions.Coverage, `ClockRegions.Defs, `ClockRegions.Direction, `ClockRegions.Experiment, `ClockRegions.Factor, `ClockRegions.Grid, `ClockRegions.Independent, `ClockRegions.Inverse, `ClockRegions.Long, `ClockRegions.Lower, `ClockRegions.Main, `ClockRegions.MetricSpaceLaw, `ClockRegions.Mimic, `ClockRegions.Moving, `ClockRegions.Noise, `ClockRegions.Obstruction, `ClockRegions.OptimalPair, `ClockRegions.Patches, `ClockRegions.Precision, `ClockRegions.Problem, `ClockRegions.Product, `ClockRegions.Rate, `ClockRegions.Region, `ClockRegions.Testing, `ClockRegions.Solution]
  let required : List Name := [`ClockRegionsChallenge.inverse_iff, `ClockRegionsChallenge.inverse_valid, `ClockRegionsChallenge.eliminate_rate, `ClockRegionsChallenge.coverage_bound, `ClockRegionsChallenge.joint_membership, `ClockRegionsChallenge.joint_coverage, `ClockRegionsChallenge.affinity_test, `ClockRegionsChallenge.necessary, `ClockRegionsChallenge.direction, `ClockRegionsChallenge.perturbation, `ClockRegionsChallenge.small_noise, `ClockRegionsChallenge.positive_shift, `ClockRegionsChallenge.maximize, `ClockRegionsChallenge.reverse_affinity, `ClockRegionsChallenge.weight_bound, `ClockRegionsChallenge.compare_weights, `ClockRegionsChallenge.support_one, `ClockRegionsChallenge.certificates, `ClockRegionsChallenge.sufficient, `ClockRegionsChallenge.separate, `ClockRegionsChallenge.monotone_mass, `ClockRegionsChallenge.finite_union, `ClockRegionsChallenge.necessary_regions, `ClockRegionsChallenge.build_regions, `ClockRegionsChallenge.criterion, `ClockRegionsChallenge.diameter, `ClockRegionsChallenge.extend_expect, `ClockRegionsChallenge.extend_event, `ClockRegionsChallenge.dual_bound, `ClockRegionsChallenge.tensor_expect, `ClockRegionsChallenge.tensor_affinity, `ClockRegionsChallenge.product_support, `ClockRegionsChallenge.factor, `ClockRegionsChallenge.attain_product, `ClockRegionsChallenge.pool_family, `ClockRegionsChallenge.shrinking_necessary, `ClockRegionsChallenge.metric_criterion, `ClockRegionsChallenge.entry_control, `ClockRegionsChallenge.age_control, `ClockRegionsChallenge.clip_bound, `ClockRegionsChallenge.shift, `ClockRegionsChallenge.include_true, `ClockRegionsChallenge.narrow, `ClockRegionsChallenge.chebyshev, `ClockRegionsChallenge.simultaneous, `ClockRegionsChallenge.bernoulli_variance, `ClockRegionsChallenge.uniform_collision, `ClockRegionsChallenge.long_coverage, `ClockRegionsChallenge.grid_entry, `ClockRegionsChallenge.grid_moment, `ClockRegionsChallenge.distinct, `ClockRegionsChallenge.continuous_basis, `ClockRegionsChallenge.distinct_degrees, `ClockRegionsChallenge.sites, `ClockRegionsChallenge.moving_basis, `ClockRegionsChallenge.block_match, `ClockRegionsChallenge.nearby, `ClockRegionsChallenge.indistinguishable, `ClockRegionsChallenge.ambiguity, `ClockRegionsChallenge.common_law, `ClockRegionsChallenge.overlap, `ClockRegionsChallenge.mix_product, `ClockRegionsChallenge.bounded_blocks]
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
