module
public meta import Lean.Elab.Command
import all SkeletonLaw.Average
import all SkeletonLaw.Block
import all SkeletonLaw.Coefficients
import all SkeletonLaw.Concentration
import all SkeletonLaw.Defs
import all SkeletonLaw.Escape
import all SkeletonLaw.Exponential
import all SkeletonLaw.Model
import all SkeletonLaw.Sectors
import all SkeletonLaw.Transform
import all SkeletonLaw.Truncate
import all SkeletonLaw.Weights
import all SkeletonLaw.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SkeletonLaw.Average, `SkeletonLaw.Block, `SkeletonLaw.Coefficients, `SkeletonLaw.Concentration, `SkeletonLaw.Defs, `SkeletonLaw.Escape, `SkeletonLaw.Exponential, `SkeletonLaw.Model, `SkeletonLaw.Sectors, `SkeletonLaw.Transform, `SkeletonLaw.Truncate, `SkeletonLaw.Weights, `SkeletonLaw.Solution]
  let required : List Name := [`SkeletonLawChallenge.relocation, `SkeletonLawChallenge.fixedRoot, `SkeletonLawChallenge.escape, `SkeletonLawChallenge.early, `SkeletonLawChallenge.late, `SkeletonLawChallenge.balance, `SkeletonLawChallenge.localWeight, `SkeletonLawChallenge.intensity, `SkeletonLawChallenge.optIdentity, `SkeletonLawChallenge.tangent, `SkeletonLawChallenge.margin, `SkeletonLawChallenge.counts, `SkeletonLawChallenge.repeats, `SkeletonLawChallenge.point, `SkeletonLawChallenge.deviation, `SkeletonLawChallenge.swap, `SkeletonLawChallenge.lin, `SkeletonLawChallenge.blockMean, `SkeletonLawChallenge.oneStep, `SkeletonLawChallenge.prodBound, `SkeletonLawChallenge.expGap, `SkeletonLawChallenge.constant, `SkeletonLawChallenge.factorBounds, `SkeletonLawChallenge.omitRisk, `SkeletonLawChallenge.transfer, `SkeletonLawChallenge.transform, `SkeletonLawChallenge.recovery, `SkeletonLawChallenge.targetBound, `SkeletonLawChallenge.coefficients, `SkeletonLawChallenge.total, `SkeletonLawChallenge.sector, `SkeletonLawChallenge.poisson, `SkeletonLawChallenge.relative, `SkeletonLawChallenge.defectTail, `SkeletonLawChallenge.compare, `SkeletonLawChallenge.productComparison, `SkeletonLawChallenge.changeLaw, `SkeletonLawChallenge.predictable]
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
