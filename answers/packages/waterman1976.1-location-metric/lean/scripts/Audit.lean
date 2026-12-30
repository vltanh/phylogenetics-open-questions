module
public meta import Lean.Elab.Command
import all LocationMetric.Block
import all LocationMetric.Cancel
import all LocationMetric.Charges
import all LocationMetric.Closure
import all LocationMetric.Compose
import all LocationMetric.Core
import all LocationMetric.DP
import all LocationMetric.Defs
import all LocationMetric.Example
import all LocationMetric.Metric
import all LocationMetric.Minimum
import all LocationMetric.Passes
import all LocationMetric.Prefix
import all LocationMetric.Reserve
import all LocationMetric.Runs
import all LocationMetric.StartFee
import all LocationMetric.Suffix
import all LocationMetric.Threshold
import all LocationMetric.Waiting
import all LocationMetric.Weave
import all LocationMetric.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`LocationMetric.Block, `LocationMetric.Cancel, `LocationMetric.Charges, `LocationMetric.Closure, `LocationMetric.Compose, `LocationMetric.Core, `LocationMetric.DP, `LocationMetric.Defs, `LocationMetric.Example, `LocationMetric.Metric, `LocationMetric.Minimum, `LocationMetric.Passes, `LocationMetric.Prefix, `LocationMetric.Reserve, `LocationMetric.Runs, `LocationMetric.StartFee, `LocationMetric.Suffix, `LocationMetric.Threshold, `LocationMetric.Waiting, `LocationMetric.Weave, `LocationMetric.Solution]
  let required : List Name := [`LocationMetricChallenge.spacing_metric, `LocationMetricChallenge.charged_metric, `LocationMetricChallenge.geometric_spacing, `LocationMetricChallenge.location_example, `LocationMetricChallenge.edit_recurrence, `LocationMetricChallenge.terminal_recurrence, `LocationMetricChallenge.suffix_update, `LocationMetricChallenge.affine_inner_minimum, `LocationMetricChallenge.attain, `LocationMetricChallenge.letter_metric, `LocationMetricChallenge.block_metric, `LocationMetricChallenge.block_charge, `LocationMetricChallenge.block_preserved, `LocationMetricChallenge.copy_bound, `LocationMetricChallenge.affine_copy, `LocationMetricChallenge.directed_le, `LocationMetricChallenge.directed_triangle, `LocationMetricChallenge.greatest, `LocationMetricChallenge.fixed, `LocationMetricChallenge.preserves, `LocationMetricChallenge.machine_metric, `LocationMetricChallenge.startup, `LocationMetricChallenge.sharp, `LocationMetricChallenge.billed_max, `LocationMetricChallenge.protected_scores, `LocationMetricChallenge.location_effect]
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
