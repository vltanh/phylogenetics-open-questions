module
public meta import Lean.Elab.Command
import all SparseQuest.Active
import all SparseQuest.Adaptive
import all SparseQuest.Confidence
import all SparseQuest.Cross
import all SparseQuest.Design
import all SparseQuest.FaultLower
import all SparseQuest.Faults
import all SparseQuest.Gadget
import all SparseQuest.GadgetDefs
import all SparseQuest.Lower
import all SparseQuest.Main
import all SparseQuest.Margin
import all SparseQuest.Maximal
import all SparseQuest.Minimax
import all SparseQuest.Model
import all SparseQuest.Posterior
import all SparseQuest.Resolution
import all SparseQuest.Screen
import all SparseQuest.Sharp
import all SparseQuest.Stream
import all SparseQuest.StreamDefs
import all SparseQuest.StreamRecovery
import all SparseQuest.Ternary
import all SparseQuest.Total
import all SparseQuest.Witness
import all SparseQuest.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SparseQuest.Active, `SparseQuest.Adaptive, `SparseQuest.Confidence, `SparseQuest.Cross, `SparseQuest.Design, `SparseQuest.FaultLower, `SparseQuest.Faults, `SparseQuest.Gadget, `SparseQuest.GadgetDefs, `SparseQuest.Lower, `SparseQuest.Main, `SparseQuest.Margin, `SparseQuest.Maximal, `SparseQuest.Minimax, `SparseQuest.Model, `SparseQuest.Posterior, `SparseQuest.Resolution, `SparseQuest.Screen, `SparseQuest.Sharp, `SparseQuest.Stream, `SparseQuest.StreamDefs, `SparseQuest.StreamRecovery, `SparseQuest.Ternary, `SparseQuest.Total, `SparseQuest.Witness, `SparseQuest.Solution]
  let required : List Name := [`SparseQuestChallenge.compatibleCard, `SparseQuestChallenge.binaryMaximal, `SparseQuestChallenge.cross_conflict, `SparseQuestChallenge.compatible_restrictions, `SparseQuestChallenge.anchorWitness, `SparseQuestChallenge.anchoredResolution, `SparseQuestChallenge.totalResolution, `SparseQuestChallenge.exactAdaptive, `SparseQuestChallenge.streamStack, `SparseQuestChallenge.streamConflict, `SparseQuestChallenge.streamTop, `SparseQuestChallenge.streamLoses, `SparseQuestChallenge.streamInvariant, `SparseQuestChallenge.streamExists, `SparseQuestChallenge.streamRecovery, `SparseQuestChallenge.transcriptCount, `SparseQuestChallenge.deterministicLower, `SparseQuestChallenge.randomizedLower, `SparseQuestChallenge.gadget, `SparseQuestChallenge.transversalGap, `SparseQuestChallenge.transversalMargin, `SparseQuestChallenge.activeBound, `SparseQuestChallenge.posteriorMembership, `SparseQuestChallenge.posteriorBound, `SparseQuestChallenge.feasibleBound, `SparseQuestChallenge.ternaryBound, `SparseQuestChallenge.depthZero, `SparseQuestChallenge.minimaxStep, `SparseQuestChallenge.informativeRoot, `SparseQuestChallenge.firstError, `SparseQuestChallenge.confidenceContains, `SparseQuestChallenge.confidenceSingleton, `SparseQuestChallenge.scoreLipschitz, `SparseQuestChallenge.weightedHoeffding, `SparseQuestChallenge.patternTail, `SparseQuestChallenge.sitePath, `SparseQuestChallenge.filterEquivalent, `SparseQuestChallenge.mandatoryCertified, `SparseQuestChallenge.manyWitnesses, `SparseQuestChallenge.faultProgress, `SparseQuestChallenge.faultBudget, `SparseQuestChallenge.faultRecovery, `SparseQuestChallenge.faultPlan, `SparseQuestChallenge.fixedFaultPlan, `SparseQuestChallenge.universalFaultPlan, `SparseQuestChallenge.adaptiveFaultLower, `SparseQuestChallenge.fixedFaultLower, `SparseQuestChallenge.sharedTable, `SparseQuestChallenge.adaptiveDistance, `SparseQuestChallenge.faultGadget, `SparseQuestChallenge.sharpFaultPlans]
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
