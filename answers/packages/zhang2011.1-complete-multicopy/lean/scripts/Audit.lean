module
public meta import Lean.Elab.Command
import all CompleteMDC.Attach
import all CompleteMDC.Blocks
import all CompleteMDC.Bridge
import all CompleteMDC.Budget
import all CompleteMDC.Charge
import all CompleteMDC.Counts
import all CompleteMDC.Cycling
import all CompleteMDC.Decision
import all CompleteMDC.Defs
import all CompleteMDC.Depth
import all CompleteMDC.Entropy
import all CompleteMDC.Envelope
import all CompleteMDC.Incidence
import all CompleteMDC.Multi
import all CompleteMDC.Reduction
import all CompleteMDC.Reward
import all CompleteMDC.Scale
import all CompleteMDC.Score
import all CompleteMDC.Shape
import all CompleteMDC.Signal
import all CompleteMDC.Split
import all CompleteMDC.Trees
import all CompleteMDC.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CompleteMDC.Attach, `CompleteMDC.Blocks, `CompleteMDC.Bridge, `CompleteMDC.Budget, `CompleteMDC.Charge, `CompleteMDC.Counts, `CompleteMDC.Cycling, `CompleteMDC.Decision, `CompleteMDC.Defs, `CompleteMDC.Depth, `CompleteMDC.Entropy, `CompleteMDC.Envelope, `CompleteMDC.Incidence, `CompleteMDC.Multi, `CompleteMDC.Reduction, `CompleteMDC.Reward, `CompleteMDC.Scale, `CompleteMDC.Score, `CompleteMDC.Shape, `CompleteMDC.Signal, `CompleteMDC.Split, `CompleteMDC.Trees, `CompleteMDC.Solution]
  let required : List Name := [`CompleteMDCChallenge.positive, `CompleteMDCChallenge.slopeBound, `CompleteMDCChallenge.entropyBound, `CompleteMDCChallenge.lower, `CompleteMDCChallenge.scale, `CompleteMDCChallenge.difference, `CompleteMDCChallenge.localCost, `CompleteMDCChallenge.globalScale, `CompleteMDCChallenge.powers, `CompleteMDCChallenge.gapMono, `CompleteMDCChallenge.certificate, `CompleteMDCChallenge.small, `CompleteMDCChallenge.gapOne, `CompleteMDCChallenge.smallPenalty, `CompleteMDCChallenge.largePenalty, `CompleteMDCChallenge.sameSize, `CompleteMDCChallenge.obstacle, `CompleteMDCChallenge.split, `CompleteMDCChallenge.leaves, `CompleteMDCChallenge.rigidity, `CompleteMDCChallenge.optimal, `CompleteMDCChallenge.perfect, `CompleteMDCChallenge.perfectCost, `CompleteMDCChallenge.triangular, `CompleteMDCChallenge.rotation, `CompleteMDCChallenge.draw, `CompleteMDCChallenge.sample, `CompleteMDCChallenge.prefixBound, `CompleteMDCChallenge.blockCounts, `CompleteMDCChallenge.quartetBound, `CompleteMDCChallenge.aggregate, `CompleteMDCChallenge.mixture, `CompleteMDCChallenge.cladeData, `CompleteMDCChallenge.inside, `CompleteMDCChallenge.count, `CompleteMDCChallenge.visible, `CompleteMDCChallenge.extra, `CompleteMDCChallenge.perEdge, `CompleteMDCChallenge.profile, `CompleteMDCChallenge.pathLengths, `CompleteMDCChallenge.crossings, `CompleteMDCChallenge.edgeEq, `CompleteMDCChallenge.signal, `CompleteMDCChallenge.cardinality, `CompleteMDCChallenge.dominate, `CompleteMDCChallenge.decideProfile, `CompleteMDCChallenge.height, `CompleteMDCChallenge.linearDepth, `CompleteMDCChallenge.minimize, `CompleteMDCChallenge.supportGrows, `CompleteMDCChallenge.addition, `CompleteMDCChallenge.graftScore, `CompleteMDCChallenge.loads, `CompleteMDCChallenge.cherry, `CompleteMDCChallenge.balance, `CompleteMDCChallenge.sumDepth, `CompleteMDCChallenge.combine, `CompleteMDCChallenge.multiCopy, `CompleteMDCChallenge.ceiling, `CompleteMDCChallenge.residual, `CompleteMDCChallenge.budget, `CompleteMDCChallenge.graphScore, `CompleteMDCChallenge.incidence, `CompleteMDCChallenge.allData, `CompleteMDCChallenge.oneCopy, `CompleteMDCChallenge.oneGene]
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
