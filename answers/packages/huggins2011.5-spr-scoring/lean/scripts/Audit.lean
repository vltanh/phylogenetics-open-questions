module
public meta import Lean.Elab.Command
import all SPRScoring.Cherry
import all SPRScoring.Cut
import all SPRScoring.Defs
import all SPRScoring.Eight
import all SPRScoring.Envelope
import all SPRScoring.Geometry
import all SPRScoring.Lift
import all SPRScoring.Move
import all SPRScoring.Potential
import all SPRScoring.Results
import all SPRScoring.Size
import all SPRScoring.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SPRScoring.Cherry, `SPRScoring.Cut, `SPRScoring.Defs, `SPRScoring.Eight, `SPRScoring.Envelope, `SPRScoring.Geometry, `SPRScoring.Lift, `SPRScoring.Move, `SPRScoring.Potential, `SPRScoring.Results, `SPRScoring.Size, `SPRScoring.Solution]
  let required : List Name := [`SPRScoringChallenge.graftGeometry, `SPRScoringChallenge.subdivisionCharge, `SPRScoringChallenge.crossMoment, `SPRScoringChallenge.increment, `SPRScoringChallenge.singleCross, `SPRScoringChallenge.residualCharge, `SPRScoringChallenge.heightStep, `SPRScoringChallenge.coupleCross, `SPRScoringChallenge.combine, `SPRScoringChallenge.discard, `SPRScoringChallenge.advance, `SPRScoringChallenge.front, `SPRScoringChallenge.strictTrap, `SPRScoringChallenge.values5, `SPRScoringChallenge.weightedTrap, `SPRScoringChallenge.escape, `SPRScoringChallenge.threshold, `SPRScoringChallenge.mapBarrier]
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
