module
public meta import Lean.Elab.Command
import all CoverTransfer
import all CoverTransfer.Alternating
import all CoverTransfer.Backward
import all CoverTransfer.Boundary
import all CoverTransfer.CladeDefs
import all CoverTransfer.Colour
import all CoverTransfer.Decode
import all CoverTransfer.Defs
import all CoverTransfer.Errors
import all CoverTransfer.Exact
import all CoverTransfer.Formula
import all CoverTransfer.Formulas
import all CoverTransfer.Guards
import all CoverTransfer.IndicatorDefs
import all CoverTransfer.Layers
import all CoverTransfer.Likelihood
import all CoverTransfer.Lineages
import all CoverTransfer.Linear
import all CoverTransfer.Main
import all CoverTransfer.Monotone
import all CoverTransfer.Nested
import all CoverTransfer.Optimum
import all CoverTransfer.PairApprox
import all CoverTransfer.PairDefs
import all CoverTransfer.Parental
import all CoverTransfer.Paths
import all CoverTransfer.PortDefs
import all CoverTransfer.Recovery
import all CoverTransfer.Repair
import all CoverTransfer.RepairDefs
import all CoverTransfer.Roots
import all CoverTransfer.RoundDefs
import all CoverTransfer.Schedule
import all CoverTransfer.Simplex
import all CoverTransfer.Solution
import all CoverTransfer.Tags
import all CoverTransfer.Tracks
import all CoverTransfer.TreeBound
import all CoverTransfer.Truncate
import all CoverTransfer.Twigs
import all CoverTransfer.Uncut
import all CoverTransfer.ZigDefs

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("lem:graph", ``CoverTransfer.recover_covers),
   ("lem:graph", ``CoverTransfer.recover_card_bound),
   ("lem:graph", ``CoverTransfer.recover_budget),
   ("lem:graph", ``CoverTransfer.exact_optimum_from_charges),
   ("lem:graph", ``CoverTransfer.fixed_factor_transfers),
   ("lem:graph", ``CoverTransfer.gap_parameter),
   ("lem:paths", ``CoverTransfer.along),
   ("lem:paths", ``CoverTransfer.paid),
   ("lem:paths", ``CoverTransfer.twoEnds),
   ("lem:paths", ``CoverTransfer.costAt),
   ("lem:paths", ``CoverTransfer.legalConstant),
   ("lem:paths", ``CoverTransfer.free),
   ("lem:cover", ``CoverTransfer.privateCost),
   ("lem:cover", ``CoverTransfer.missingCost),
   ("lem:cover", ``CoverTransfer.noPort),
   ("lem:cover", ``CoverTransfer.patch),
   ("lem:cover", ``CoverTransfer.coverTrace),
   ("lem:cover", ``CoverTransfer.minimumTrace),
   ("lem:cover", ``CoverTransfer.transfer),
   ("lem:word", ``CoverTransfer.extract),
   ("lem:repeat", ``CoverTransfer.feasible),
   ("lem:repeat", ``CoverTransfer.repeatGap),
   ("lem:repeat", ``CoverTransfer.layerTest),
   ("lem:encode", ``CoverTransfer.pairTest),
   ("lem:encode", ``CoverTransfer.tripleTest),
   ("lem:encode", ``CoverTransfer.clause),
   ("lem:encode", ``CoverTransfer.normalize),
   ("lem:encode", ``CoverTransfer.polarity),
   ("lem:encode", ``CoverTransfer.testLaw),
   ("lem:encode", ``CoverTransfer.encode),
   ("lem:round", ``CoverTransfer.portTest),
   ("lem:round", ``CoverTransfer.degreeBound),
   ("lem:round", ``CoverTransfer.chargeErrors),
   ("lem:round", ``CoverTransfer.linearGap),
   ("lem:word", ``CoverTransfer.validOrder),
   ("lem:word", ``CoverTransfer.optimizeRoute),
   ("lem:word", ``CoverTransfer.exactEnergy),
   ("lem:word", ``CoverTransfer.energyZero),
   ("lem:encode", ``CoverTransfer.decision),
   ("lem:round", ``CoverTransfer.boundedLoss),
   ("lem:conditional", ``CoverTransfer.augmented),
   ("lem:conditional", ``CoverTransfer.labelled),
   ("lem:conditional", ``CoverTransfer.oneRun),
   ("lem:repair", ``CoverTransfer.suppressArc),
   ("lem:repair", ``CoverTransfer.repairFees),
   ("lem:repair", ``CoverTransfer.colourBudget),
   ("lem:repair", ``CoverTransfer.paletteCharge),
   ("lem:repair", ``CoverTransfer.bundleIdentity),
   ("lem:ports", ``CoverTransfer.fixedWord),
   ("lem:ports", ``CoverTransfer.splitRequest),
   ("lem:ports", ``CoverTransfer.paidMismatch),
   ("lem:ports", ``CoverTransfer.passDecoding),
   ("lem:ports", ``CoverTransfer.chargeStatic),
   ("lem:ports", ``CoverTransfer.staticRoutes),
   ("lem:guards", ``CoverTransfer.twoGuards),
   ("lem:guards", ``CoverTransfer.wireLow),
   ("lem:guards", ``CoverTransfer.guardAccount),
   ("lem:guards", ``CoverTransfer.constantWire),
   ("lem:guards", ``CoverTransfer.staticScore),
   ("lem:ports", ``CoverTransfer.railSchedule),
   ("thm:uncut", ``CoverTransfer.decodeBest),
   ("thm:uncut", ``CoverTransfer.uncutIdentity),
   ("thm:uncut", ``CoverTransfer.uncutGap),
   ("lem:ports", ``CoverTransfer.clauseDecoding),
   ("lem:ports", ``CoverTransfer.staticClauseRoutes),
   ("lem:guards", ``CoverTransfer.clauseUpper),
   ("lem:guards", ``CoverTransfer.clauseLower),
   ("thm:clause", ``CoverTransfer.clauseIdentity),
   ("thm:clause", ``CoverTransfer.recoverAssignment),
   ("thm:clause", ``CoverTransfer.repetitionFactor),
   ("lem:dual", ``CoverTransfer.omittedDual),
   ("lem:dual", ``CoverTransfer.halfRows),
   ("lem:dual", ``CoverTransfer.relaxationGap),
   ("lem:alt", ``CoverTransfer.replayLeft),
   ("lem:alt", ``CoverTransfer.anyLeftLabelling),
   ("lem:alt", ``CoverTransfer.explicitZig),
   ("lem:alt", ``CoverTransfer.zigMinimum),
   ("lem:alt", ``CoverTransfer.alternatingRatio),
   ("lem:truncate", ``CoverTransfer.truncateExists),
   ("lem:truncate", ``CoverTransfer.prefixMass),
   ("lem:truncate", ``CoverTransfer.doubleVariation),
   ("lem:tree", ``CoverTransfer.leafMessage),
   ("lem:tree", ``CoverTransfer.forestLabelling),
   ("lem:orientation", ``CoverTransfer.orientDemand),
   ("lem:orientation", ``CoverTransfer.orientForest),
   ("lem:orientation", ``CoverTransfer.integralCost),
   ("lem:orientation", ``CoverTransfer.nestedDouble),
   ("thm:nested", ``CoverTransfer.rootTable),
   ("thm:nested", ``CoverTransfer.fixedTreeCost),
   ("thm:nested", ``CoverTransfer.twigRatio),
   ("lem:tracks", ``CoverTransfer.sameSource),
   ("lem:tracks", ``CoverTransfer.disjointTracks),
   ("lem:tracks", ``CoverTransfer.splitArcs),
   ("lem:tracks", ``CoverTransfer.pathLoss),
   ("lem:tracks", ``CoverTransfer.exceptionalBound),
   ("lem:tracks", ``CoverTransfer.chooseSwitch),
   ("lem:tracks", ``CoverTransfer.completeIndicators),
   ("lem:reversal", ``CoverTransfer.arrowSum),
   ("lem:reversal", ``CoverTransfer.reverseImplication),
   ("lem:reversal", ``CoverTransfer.trackRebate),
   ("lem:reversal", ``CoverTransfer.backwardFull),
   ("lem:reversal", ``CoverTransfer.edgeBound),
   ("lem:reversal", ``CoverTransfer.edgeFull),
   ("lem:decode", ``CoverTransfer.taggedReticBound),
   ("lem:decode", ``CoverTransfer.softDecodes),
   ("lem:encodeTag", ``CoverTransfer.parentFit),
   ("lem:encodeTag", ``CoverTransfer.fullBase),
   ("lem:encodeTag", ``CoverTransfer.tagFeasible),
   ("lem:encodeTag", ``CoverTransfer.exactTagFee),
   ("lem:encodeTag", ``CoverTransfer.softEncodes),
   ("thm:budget", ``CoverTransfer.budgetReduction),
   ("lem:rows", ``CoverTransfer.flagsIff),
   ("lem:rows", ``CoverTransfer.clauseRows),
   ("lem:rows", ``CoverTransfer.splitClause),
   ("lem:tracks", ``CoverTransfer.optimalTracks),
   ("thm:budget", ``CoverTransfer.omnianBudget),
   ("thm:approx", ``CoverTransfer.averageTags),
   ("thm:approx", ``CoverTransfer.approximateTags),
   ("lem:lineage", ``CoverTransfer.introduced),
   ("lem:lineage", ``CoverTransfer.inheritSet),
   ("lem:lineage", ``CoverTransfer.bestPrice),
   ("lem:lineage", ``CoverTransfer.priceLower),
   ("lem:lineage", ``CoverTransfer.newParents),
   ("lem:lineage", ``CoverTransfer.twoStatePrice),
   ("lem:observed", ``CoverTransfer.colourMap),
   ("lem:observed", ``CoverTransfer.parentSupport),
   ("thm:simplex", ``CoverTransfer.directLeaf),
   ("thm:simplex", ``CoverTransfer.parentalSwitch),
   ("lem:large", ``CoverTransfer.fullLight),
   ("lem:large", ``CoverTransfer.simplifyPartial),
   ("lem:large", ``CoverTransfer.simplifyFull),
   ("lem:large", ``CoverTransfer.limitComplex),
   ("lem:large", ``CoverTransfer.keepParents),
   ("lem:large", ``CoverTransfer.compareParents),
   ("thm:parental", ``CoverTransfer.parentalRatio),
   ("thm:parental", ``CoverTransfer.menuBound),
   ("thm:parental", ``CoverTransfer.parentalProjection),
   ("thm:parental", ``CoverTransfer.parentalBranch),
   ("thm:likelihood", ``CoverTransfer.jointRatio),
   ("thm:likelihood", ``CoverTransfer.summedLikelihood),
   ("thm:likelihood", ``CoverTransfer.likelihoodGap)]

elab "#audit_covered" : command => do
  let env ← getEnv
  let included : List Name := [`CoverTransfer, `CoverTransfer.Alternating, `CoverTransfer.Backward, `CoverTransfer.Boundary, `CoverTransfer.CladeDefs, `CoverTransfer.Colour, `CoverTransfer.Decode, `CoverTransfer.Defs, `CoverTransfer.Errors, `CoverTransfer.Exact, `CoverTransfer.Formula, `CoverTransfer.Formulas, `CoverTransfer.Guards, `CoverTransfer.IndicatorDefs, `CoverTransfer.Layers, `CoverTransfer.Likelihood, `CoverTransfer.Lineages, `CoverTransfer.Linear, `CoverTransfer.Main, `CoverTransfer.Monotone, `CoverTransfer.Nested, `CoverTransfer.Optimum, `CoverTransfer.PairApprox, `CoverTransfer.PairDefs, `CoverTransfer.Parental, `CoverTransfer.Paths, `CoverTransfer.PortDefs, `CoverTransfer.Recovery, `CoverTransfer.Repair, `CoverTransfer.RepairDefs, `CoverTransfer.Roots, `CoverTransfer.RoundDefs, `CoverTransfer.Schedule, `CoverTransfer.Simplex, `CoverTransfer.Solution, `CoverTransfer.Tags, `CoverTransfer.Tracks, `CoverTransfer.TreeBound, `CoverTransfer.Truncate, `CoverTransfer.Twigs, `CoverTransfer.Uncut, `CoverTransfer.ZigDefs]
  let required : List Name := [`CoverTransfer.recover_covers, `CoverTransfer.recover_card_bound, `CoverTransfer.recover_budget, `CoverTransfer.exact_optimum_from_charges, `CoverTransfer.fixed_factor_transfers, `CoverTransfer.gap_parameter, `CoverTransfer.along, `CoverTransfer.paid, `CoverTransfer.twoEnds, `CoverTransfer.costAt, `CoverTransfer.legalConstant, `CoverTransfer.free, `CoverTransfer.privateCost, `CoverTransfer.missingCost, `CoverTransfer.noPort, `CoverTransfer.patch, `CoverTransfer.coverTrace, `CoverTransfer.minimumTrace, `CoverTransfer.transfer, `CoverTransfer.extract, `CoverTransfer.feasible, `CoverTransfer.repeatGap, `CoverTransfer.layerTest, `CoverTransfer.pairTest, `CoverTransfer.tripleTest, `CoverTransfer.clause, `CoverTransfer.normalize, `CoverTransfer.polarity, `CoverTransfer.testLaw, `CoverTransfer.encode, `CoverTransfer.portTest, `CoverTransfer.degreeBound, `CoverTransfer.chargeErrors, `CoverTransfer.linearGap, `CoverTransfer.validOrder, `CoverTransfer.optimizeRoute, `CoverTransfer.exactEnergy, `CoverTransfer.energyZero, `CoverTransfer.decision, `CoverTransfer.boundedLoss, `CoverTransfer.augmented, `CoverTransfer.labelled, `CoverTransfer.oneRun, `CoverTransfer.suppressArc, `CoverTransfer.repairFees, `CoverTransfer.colourBudget, `CoverTransfer.paletteCharge, `CoverTransfer.bundleIdentity, `CoverTransfer.fixedWord, `CoverTransfer.splitRequest, `CoverTransfer.paidMismatch, `CoverTransfer.passDecoding, `CoverTransfer.chargeStatic, `CoverTransfer.staticRoutes, `CoverTransfer.twoGuards, `CoverTransfer.wireLow, `CoverTransfer.guardAccount, `CoverTransfer.constantWire, `CoverTransfer.staticScore, `CoverTransfer.railSchedule, `CoverTransfer.decodeBest, `CoverTransfer.uncutIdentity, `CoverTransfer.uncutGap, `CoverTransfer.clauseDecoding, `CoverTransfer.staticClauseRoutes, `CoverTransfer.clauseUpper, `CoverTransfer.clauseLower, `CoverTransfer.clauseIdentity, `CoverTransfer.recoverAssignment, `CoverTransfer.repetitionFactor, `CoverTransfer.omittedDual, `CoverTransfer.halfRows, `CoverTransfer.relaxationGap, `CoverTransfer.replayLeft, `CoverTransfer.anyLeftLabelling, `CoverTransfer.explicitZig, `CoverTransfer.zigMinimum, `CoverTransfer.alternatingRatio, `CoverTransfer.truncateExists, `CoverTransfer.prefixMass, `CoverTransfer.doubleVariation, `CoverTransfer.leafMessage, `CoverTransfer.forestLabelling, `CoverTransfer.orientDemand, `CoverTransfer.orientForest, `CoverTransfer.integralCost, `CoverTransfer.nestedDouble, `CoverTransfer.rootTable, `CoverTransfer.fixedTreeCost, `CoverTransfer.twigRatio, `CoverTransfer.sameSource, `CoverTransfer.disjointTracks, `CoverTransfer.splitArcs, `CoverTransfer.pathLoss, `CoverTransfer.exceptionalBound, `CoverTransfer.chooseSwitch, `CoverTransfer.completeIndicators, `CoverTransfer.arrowSum, `CoverTransfer.reverseImplication, `CoverTransfer.trackRebate, `CoverTransfer.backwardFull, `CoverTransfer.edgeBound, `CoverTransfer.edgeFull, `CoverTransfer.taggedReticBound, `CoverTransfer.softDecodes, `CoverTransfer.parentFit, `CoverTransfer.fullBase, `CoverTransfer.tagFeasible, `CoverTransfer.exactTagFee, `CoverTransfer.softEncodes, `CoverTransfer.budgetReduction, `CoverTransfer.flagsIff, `CoverTransfer.clauseRows, `CoverTransfer.splitClause, `CoverTransfer.optimalTracks, `CoverTransfer.omnianBudget, `CoverTransfer.averageTags, `CoverTransfer.approximateTags, `CoverTransfer.introduced, `CoverTransfer.inheritSet, `CoverTransfer.bestPrice, `CoverTransfer.priceLower, `CoverTransfer.newParents, `CoverTransfer.twoStatePrice, `CoverTransfer.colourMap, `CoverTransfer.parentSupport, `CoverTransfer.directLeaf, `CoverTransfer.parentalSwitch, `CoverTransfer.fullLight, `CoverTransfer.simplifyPartial, `CoverTransfer.simplifyFull, `CoverTransfer.limitComplex, `CoverTransfer.keepParents, `CoverTransfer.compareParents, `CoverTransfer.parentalRatio, `CoverTransfer.menuBound, `CoverTransfer.parentalProjection, `CoverTransfer.parentalBranch, `CoverTransfer.jointRatio, `CoverTransfer.summedLikelihood, `CoverTransfer.likelihoodGap]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#audit_covered
