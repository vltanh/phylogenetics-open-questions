module
public meta import Lean.Elab.Command
import all SidedSplits.Ballots
import all SidedSplits.Continuity
import all SidedSplits.Core
import all SidedSplits.Cuts
import all SidedSplits.Distance
import all SidedSplits.Endpoints
import all SidedSplits.Examples
import all SidedSplits.Fixed
import all SidedSplits.Flat
import all SidedSplits.Intervals
import all SidedSplits.Laminar
import all SidedSplits.Layers
import all SidedSplits.Orientation
import all SidedSplits.Projection
import all SidedSplits.Quartet
import all SidedSplits.Sorted
import all SidedSplits.Switch
import all SidedSplits.Tables
import all SidedSplits.Tree
import all SidedSplits.Triple
import all SidedSplits.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SidedSplits.Ballots, `SidedSplits.Continuity, `SidedSplits.Core, `SidedSplits.Cuts, `SidedSplits.Distance, `SidedSplits.Endpoints, `SidedSplits.Examples, `SidedSplits.Fixed, `SidedSplits.Flat, `SidedSplits.Intervals, `SidedSplits.Laminar, `SidedSplits.Layers, `SidedSplits.Orientation, `SidedSplits.Projection, `SidedSplits.Quartet, `SidedSplits.Sorted, `SidedSplits.Switch, `SidedSplits.Tables, `SidedSplits.Tree, `SidedSplits.Triple, `SidedSplits.Solution]
  let required : List Name := [`SidedSplitsChallenge.global_gap_compatibility, `SidedSplitsChallenge.positive_compatible, `SidedSplitsChallenge.symmetric_score, `SidedSplitsChallenge.one_sided_score, `SidedSplitsChallenge.positive_parameters, `SidedSplitsChallenge.compatible_reconstruction, `SidedSplitsChallenge.intermediate, `SidedSplitsChallenge.reconstruction_continuous, `SidedSplitsChallenge.gapReconstruction_continuous, `SidedSplitsChallenge.symmetric_endpoint, `SidedSplitsChallenge.ultrametric_endpoint, `SidedSplitsChallenge.global_gap_endpoints, `SidedSplitsChallenge.weighted_star_example, `SidedSplitsChallenge.overlapping_sides_example, `SidedSplitsChallenge.score_stable, `SidedSplitsChallenge.gapWeight_stable, `SidedSplitsChallenge.positive_restricts, `SidedSplitsChallenge.gapWeight_restrict, `SidedSplitsChallenge.separated_score, `SidedSplitsChallenge.table_updates, `SidedSplitsChallenge.prefix_iff, `SidedSplitsChallenge.gap_test, `SidedSplitsChallenge.gap_score, `SidedSplitsChallenge.unanimous, `SidedSplitsChallenge.sample_metric, `SidedSplitsChallenge.swing, `SidedSplitsChallenge.ends_differ, `SidedSplitsChallenge.interior_support]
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
