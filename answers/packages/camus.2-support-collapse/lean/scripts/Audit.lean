module
public meta import Lean.Elab.Command
import all CamusCollapse.Bounds
import all CamusCollapse.Channels
import all CamusCollapse.Defs
import all CamusCollapse.Experiment
import all CamusCollapse.ExperimentData
import all CamusCollapse.Hoeffding
import all CamusCollapse.Order
import all CamusCollapse.Phase
import all CamusCollapse.Product
import all CamusCollapse.Risk
import all CamusCollapse.Threshold
import all CamusCollapse.Main
import all CamusCollapse.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CamusCollapse.Bounds, `CamusCollapse.Channels, `CamusCollapse.Defs, `CamusCollapse.Experiment, `CamusCollapse.ExperimentData, `CamusCollapse.Hoeffding, `CamusCollapse.Order, `CamusCollapse.Phase, `CamusCollapse.Product, `CamusCollapse.Risk, `CamusCollapse.Threshold, `CamusCollapse.Main, `CamusCollapse.Solution]
  let required : List Name := [`CamusCollapseChallenge.atomDist, `CamusCollapseChallenge.mixedLaw, `CamusCollapseChallenge.gapRange, `CamusCollapseChallenge.twoMargins, `CamusCollapseChallenge.oneMargins, `CamusCollapseChallenge.pair_iff, `CamusCollapseChallenge.single_iff, `CamusCollapseChallenge.uniformSingle, `CamusCollapseChallenge.two_label_contamination, `CamusCollapseChallenge.one_label_contamination, `CamusCollapseChallenge.cutoff_retention_odds, `CamusCollapseChallenge.oneTrial, `CamusCollapseChallenge.jointLaw, `CamusCollapseChallenge.sampleTail, `CamusCollapseChallenge.gapTail, `CamusCollapseChallenge.pairRisk, `CamusCollapseChallenge.singleRisk, `CamusCollapseChallenge.survival, `CamusCollapseChallenge.matchAccuracy, `CamusCollapseChallenge.fullMass, `CamusCollapseChallenge.visible, `CamusCollapseChallenge.phase, `CamusCollapseChallenge.comparison, `CamusCollapseChallenge.scaleInvariant, `CamusCollapseChallenge.validChannels, `CamusCollapseChallenge.opposite_calibrated_examples, `CamusCollapseChallenge.defaultRecovery, `CamusCollapseChallenge.selectedMass, `CamusCollapseChallenge.extraErrors, `CamusCollapseChallenge.certificateSound, `CamusCollapseChallenge.pairedWitnesses, `CamusCollapseChallenge.witnessOptima]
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
