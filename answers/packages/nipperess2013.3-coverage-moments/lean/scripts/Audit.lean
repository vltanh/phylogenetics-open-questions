module
public meta import Lean.Elab.Command
import all PDCoverage.Axis
import all PDCoverage.Crossing
import all PDCoverage.Defs
import all PDCoverage.IDefs
import all PDCoverage.Independence
import all PDCoverage.Population
import all PDCoverage.Process
import all PDCoverage.Published
import all PDCoverage.Results
import all PDCoverage.Sampling
import all PDCoverage.Stopped
import all PDCoverage.Transitions
import all PDCoverage.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`PDCoverage.Axis, `PDCoverage.Crossing, `PDCoverage.Defs, `PDCoverage.IDefs, `PDCoverage.Independence, `PDCoverage.Population, `PDCoverage.Process, `PDCoverage.Published, `PDCoverage.Results, `PDCoverage.Sampling, `PDCoverage.Stopped, `PDCoverage.Transitions, `PDCoverage.Solution]
  let required : List Name := [`PDCoverageChallenge.avoid_probability, `PDCoverageChallenge.hit_probability, `PDCoverageChallenge.pd_mean, `PDCoverageChallenge.pd_second_moment, `PDCoverageChallenge.pd_variance, `PDCoverageChallenge.held_out_coverage, `PDCoverageChallenge.coverage_interpolation, `PDCoverageChallenge.mixture_variance, `PDCoverageChallenge.branchMean, `PDCoverageChallenge.tablePD, `PDCoverageChallenge.ratioDrop, `PDCoverageChallenge.endBounds, `PDCoverageChallenge.joint, `PDCoverageChallenge.heldStep, `PDCoverageChallenge.lastHeld, `PDCoverageChallenge.monotoneAxis, `PDCoverageChallenge.emptyObserved, `PDCoverageChallenge.fullSample, `PDCoverageChallenge.unitMass, `PDCoverageChallenge.avoidStop, `PDCoverageChallenge.signedStop, `PDCoverageChallenge.firstStop, `PDCoverageChallenge.secondStop, `PDCoverageChallenge.varianceStop, `PDCoverageChallenge.independent, `PDCoverageChallenge.heldMiss, `PDCoverageChallenge.coverageUnbiased, `PDCoverageChallenge.rootedUnbiased, `PDCoverageChallenge.grouped, `PDCoverageChallenge.geometricSteps, `PDCoverageChallenge.pdSteps, `PDCoverageChallenge.coverageSteps, `PDCoverageChallenge.crossing]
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
