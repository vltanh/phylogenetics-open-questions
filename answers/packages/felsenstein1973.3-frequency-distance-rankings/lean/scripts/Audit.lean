module
public meta import Lean.Elab.Command
import all DriftDistance.Choice
import all DriftDistance.Defs
import all DriftDistance.Link
import all DriftDistance.Main
import all DriftDistance.Metric
import all DriftDistance.Natural
import all DriftDistance.Nuisance
import all DriftDistance.Policy
import all DriftDistance.Profile
import all DriftDistance.Radical
import all DriftDistance.Six
import all DriftDistance.Slices
import all DriftDistance.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DriftDistance.Choice, `DriftDistance.Defs, `DriftDistance.Link, `DriftDistance.Main, `DriftDistance.Metric, `DriftDistance.Natural, `DriftDistance.Nuisance, `DriftDistance.Policy, `DriftDistance.Profile, `DriftDistance.Radical, `DriftDistance.Six, `DriftDistance.Slices, `DriftDistance.Solution]
  let required : List Name := [`DriftDistanceChallenge.quadratic_identity, `DriftDistanceChallenge.closest_pair, `DriftDistanceChallenge.exact_factor, `DriftDistanceChallenge.independent_loci, `DriftDistanceChallenge.offdiag_range, `DriftDistanceChallenge.metric_properties, `DriftDistanceChallenge.distinct_winners, `DriftDistanceChallenge.forced_pair, `DriftDistanceChallenge.all_equal, `DriftDistanceChallenge.universal_metric_iff, `DriftDistanceChallenge.radical_order, `DriftDistanceChallenge.same_count_obstruction, `DriftDistanceChallenge.four_reduction, `DriftDistanceChallenge.success_reversal, `DriftDistanceChallenge.agreement_reversal, `DriftDistanceChallenge.profiled_reversal, `DriftDistanceChallenge.affinity_formula, `DriftDistanceChallenge.chord_order, `DriftDistanceChallenge.kur_frequency, `DriftDistanceChallenge.limit_policy, `DriftDistanceChallenge.benchmark_gap, `DriftDistanceChallenge.no_uniform_rule, `DriftDistanceChallenge.nuisance_sets, `DriftDistanceChallenge.profiled_rule]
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
