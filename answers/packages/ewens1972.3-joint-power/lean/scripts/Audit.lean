module
public meta import Lean.Elab.Command
import all JointNeutrality.Ancestry
import all JointNeutrality.Comparisons
import all JointNeutrality.Cut
import all JointNeutrality.Defs
import all JointNeutrality.Direction
import all JointNeutrality.Event
import all JointNeutrality.Examples
import all JointNeutrality.Laws
import all JointNeutrality.Models
import all JointNeutrality.Panel
import all JointNeutrality.Power
import all JointNeutrality.Scores
import all JointNeutrality.Uniform
import all JointNeutrality.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`JointNeutrality.Ancestry, `JointNeutrality.Comparisons, `JointNeutrality.Cut, `JointNeutrality.Defs, `JointNeutrality.Direction, `JointNeutrality.Event, `JointNeutrality.Examples, `JointNeutrality.Laws, `JointNeutrality.Models, `JointNeutrality.Panel, `JointNeutrality.Power, `JointNeutrality.Scores, `JointNeutrality.Uniform, `JointNeutrality.Solution]
  let required : List Name := [`JointNeutralityChallenge.all_loci, `JointNeutralityChallenge.all_sequence, `JointNeutralityChallenge.all_sisters, `JointNeutralityChallenge.robust_sisters, `JointNeutralityChallenge.fractional, `JointNeutralityChallenge.mean_mix, `JointNeutralityChallenge.law_mix, `JointNeutralityChallenge.mix_level, `JointNeutralityChallenge.collapse, `JointNeutralityChallenge.blind, `JointNeutralityChallenge.law_cond, `JointNeutralityChallenge.restrict_mean, `JointNeutralityChallenge.cancel, `JointNeutralityChallenge.cutoff, `JointNeutralityChallenge.size_test, `JointNeutralityChallenge.calibrate, `JointNeutralityChallenge.optimal, `JointNeutralityChallenge.equality, `JointNeutralityChallenge.crossing, `JointNeutralityChallenge.two_rates, `JointNeutralityChallenge.sharp, `JointNeutralityChallenge.event_identity, `JointNeutralityChallenge.robust, `JointNeutralityChallenge.best_score, `JointNeutralityChallenge.most_powerful, `JointNeutralityChallenge.coarse_bound, `JointNeutralityChallenge.selected_event, `JointNeutralityChallenge.ewens, `JointNeutralityChallenge.joint_null, `JointNeutralityChallenge.predictive, `JointNeutralityChallenge.conditional_bound, `JointNeutralityChallenge.hidden_parent, `JointNeutralityChallenge.event_gap, `JointNeutralityChallenge.impossible, `JointNeutralityChallenge.spatial_law, `JointNeutralityChallenge.spatial_power, `JointNeutralityChallenge.serial_law, `JointNeutralityChallenge.serial_power, `JointNeutralityChallenge.loci_law, `JointNeutralityChallenge.loci_power, `JointNeutralityChallenge.scale_ratio, `JointNeutralityChallenge.reference_scale, `JointNeutralityChallenge.common_founder, `JointNeutralityChallenge.shared_scale, `JointNeutralityChallenge.independent, `JointNeutralityChallenge.reference_choice, `JointNeutralityChallenge.monotone_score, `JointNeutralityChallenge.matched, `JointNeutralityChallenge.conditional_gain, `JointNeutralityChallenge.separation]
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
