module
public meta import Lean.Elab.Command
import all LevelTwoWern.Arms
import all LevelTwoWern.Blobs
import all LevelTwoWern.Bridge
import all LevelTwoWern.Cases
import all LevelTwoWern.Clades
import all LevelTwoWern.Collision
import all LevelTwoWern.Connected
import all LevelTwoWern.Counting
import all LevelTwoWern.Cuts
import all LevelTwoWern.Cycles
import all LevelTwoWern.Defs
import all LevelTwoWern.Degree
import all LevelTwoWern.Distinct
import all LevelTwoWern.Factor
import all LevelTwoWern.FactorDefs
import all LevelTwoWern.Forbidden
import all LevelTwoWern.Frame
import all LevelTwoWern.Gain
import all LevelTwoWern.GraftClades
import all LevelTwoWern.Iso
import all LevelTwoWern.Live
import all LevelTwoWern.Lower
import all LevelTwoWern.Main
import all LevelTwoWern.MakeFrame
import all LevelTwoWern.Matching
import all LevelTwoWern.Moore
import all LevelTwoWern.Normal
import all LevelTwoWern.Normalized
import all LevelTwoWern.Options
import all LevelTwoWern.Parallel
import all LevelTwoWern.Patterns
import all LevelTwoWern.Positive
import all LevelTwoWern.Replace
import all LevelTwoWern.Scaffold
import all LevelTwoWern.Schedule
import all LevelTwoWern.Sharp
import all LevelTwoWern.Signature
import all LevelTwoWern.Six
import all LevelTwoWern.Support
import all LevelTwoWern.SupportDefs
import all LevelTwoWern.Suppression
import all LevelTwoWern.SwitchTree
import all LevelTwoWern.Switches
import all LevelTwoWern.Template
import all LevelTwoWern.Theta
import all LevelTwoWern.Validity
import all LevelTwoWern.WitnessGain
import all LevelTwoWern.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`LevelTwoWern.Arms, `LevelTwoWern.Blobs, `LevelTwoWern.Bridge, `LevelTwoWern.Cases, `LevelTwoWern.Clades, `LevelTwoWern.Collision, `LevelTwoWern.Connected, `LevelTwoWern.Counting, `LevelTwoWern.Cuts, `LevelTwoWern.Cycles, `LevelTwoWern.Defs, `LevelTwoWern.Degree, `LevelTwoWern.Distinct, `LevelTwoWern.Factor, `LevelTwoWern.FactorDefs, `LevelTwoWern.Forbidden, `LevelTwoWern.Frame, `LevelTwoWern.Gain, `LevelTwoWern.GraftClades, `LevelTwoWern.Iso, `LevelTwoWern.Live, `LevelTwoWern.Lower, `LevelTwoWern.Main, `LevelTwoWern.MakeFrame, `LevelTwoWern.Matching, `LevelTwoWern.Moore, `LevelTwoWern.Normal, `LevelTwoWern.Normalized, `LevelTwoWern.Options, `LevelTwoWern.Parallel, `LevelTwoWern.Patterns, `LevelTwoWern.Positive, `LevelTwoWern.Replace, `LevelTwoWern.Scaffold, `LevelTwoWern.Schedule, `LevelTwoWern.Sharp, `LevelTwoWern.Signature, `LevelTwoWern.Six, `LevelTwoWern.Support, `LevelTwoWern.SupportDefs, `LevelTwoWern.Suppression, `LevelTwoWern.SwitchTree, `LevelTwoWern.Switches, `LevelTwoWern.Template, `LevelTwoWern.Theta, `LevelTwoWern.Validity, `LevelTwoWern.WitnessGain, `LevelTwoWern.Solution]
  let required : List Name := [`LevelTwoWernChallenge.graft_simple, `LevelTwoWernChallenge.seven_port_collision, `LevelTwoWernChallenge.grafted_collision, `LevelTwoWernChallenge.conditional_one_gain_collision, `LevelTwoWernChallenge.irreversible_separation, `LevelTwoWernChallenge.level_two_needs_six, `LevelTwoWernChallenge.six_leaf_shape, `LevelTwoWernChallenge.transfer_support, `LevelTwoWernChallenge.suppression_counterexample, `LevelTwoWernChallenge.six_observations, `LevelTwoWernChallenge.three_states_separate, `LevelTwoWernChallenge.paired_observations, `LevelTwoWernChallenge.six_leaf_containment, `LevelTwoWernChallenge.six_leaf_quartets_determine_unrooted_graph, `LevelTwoWernChallenge.two_support, `LevelTwoWernChallenge.small_support]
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
