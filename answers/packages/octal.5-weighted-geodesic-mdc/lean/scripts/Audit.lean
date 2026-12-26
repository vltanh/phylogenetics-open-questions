module
public meta import Lean.Elab.Command
import all CompletionCosts.Basic
import all CompletionCosts.Choose
import all CompletionCosts.Compose
import all CompletionCosts.Count
import all CompletionCosts.Graft
import all CompletionCosts.Length
import all CompletionCosts.Lineage
import all CompletionCosts.Main
import all CompletionCosts.Matching
import all CompletionCosts.Metric
import all CompletionCosts.Model
import all CompletionCosts.Optimum
import all CompletionCosts.Projection
import all CompletionCosts.Quartet
import all CompletionCosts.Retain
import all CompletionCosts.Step
import all CompletionCosts.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CompletionCosts.Basic, `CompletionCosts.Choose, `CompletionCosts.Compose, `CompletionCosts.Count, `CompletionCosts.Graft, `CompletionCosts.Length, `CompletionCosts.Lineage, `CompletionCosts.Main, `CompletionCosts.Matching, `CompletionCosts.Metric, `CompletionCosts.Model, `CompletionCosts.Optimum, `CompletionCosts.Projection, `CompletionCosts.Quartet, `CompletionCosts.Retain, `CompletionCosts.Step, `CompletionCosts.Solution]
  let required : List Name := [`CompletionCostsChallenge.labels_join, `CompletionCostsChallenge.labels_leaf, `CompletionCostsChallenge.labels_nonempty, `CompletionCostsChallenge.root_clade, `CompletionCostsChallenge.label_subset, `CompletionCostsChallenge.cluster_nonempty, `CompletionCostsChallenge.singleton_clade, `CompletionCostsChallenge.laminar, `CompletionCostsChallenge.restrictSelf, `CompletionCostsChallenge.completionTrans, `CompletionCostsChallenge.graft, `CompletionCostsChallenge.upperClade, `CompletionCostsChallenge.insertionChoice, `CompletionCostsChallenge.lineageCover, `CompletionCostsChallenge.lineagePositive, `CompletionCostsChallenge.coverBound, `CompletionCostsChallenge.lineageOne, `CompletionCostsChallenge.lineageZero, `CompletionCostsChallenge.restrictionBound, `CompletionCostsChallenge.lineageLower, `CompletionCostsChallenge.lineageIdentity, `CompletionCostsChallenge.splitSidesCard, `CompletionCostsChallenge.insertOptimal, `CompletionCostsChallenge.lineageAttains, `CompletionCostsChallenge.mdcOptimal, `CompletionCostsChallenge.retainsEligible, `CompletionCostsChallenge.onlyEligible, `CompletionCostsChallenge.retainAll, `CompletionCostsChallenge.retainedPenalty, `CompletionCostsChallenge.normalizedResidual, `CompletionCostsChallenge.normalizedOptimal, `CompletionCostsChallenge.normalizedUnique, `CompletionCostsChallenge.normalizedPositive, `CompletionCostsChallenge.normalizedGlobal, `CompletionCostsChallenge.faceResidual, `CompletionCostsChallenge.closestFace, `CompletionCostsChallenge.positiveFace, `CompletionCostsChallenge.projectionBound, `CompletionCostsChallenge.placementDiameter, `CompletionCostsChallenge.matchingLower, `CompletionCostsChallenge.matchingUpper, `CompletionCostsChallenge.splitMoveBounds, `CompletionCostsChallenge.matchingApprox, `CompletionCostsChallenge.quartetJoint, `CompletionCostsChallenge.quartetCertificate, `CompletionCostsChallenge.quartetMovement, `CompletionCostsChallenge.quartetTriples]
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
