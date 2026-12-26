module
public meta import Lean.Elab.Command
import all ResetClock.Between
import all ResetClock.Box
import all ResetClock.Data
import all ResetClock.Defs
import all ResetClock.Evidence
import all ResetClock.Extrema
import all ResetClock.Fit
import all ResetClock.Kernel
import all ResetClock.Pair
import all ResetClock.Range
import all ResetClock.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ResetClock.Between, `ResetClock.Box, `ResetClock.Data, `ResetClock.Defs, `ResetClock.Evidence, `ResetClock.Extrema, `ResetClock.Fit, `ResetClock.Kernel, `ResetClock.Pair, `ResetClock.Range, `ResetClock.Solution]
  let required : List Name := [`ResetClockChallenge.kernel, `ResetClockChallenge.propagate, `ResetClockChallenge.along, `ResetClockChallenge.centered, `ResetClockChallenge.trace, `ResetClockChallenge.clock, `ResetClockChallenge.rescale, `ResetClockChallenge.inverse, `ResetClockChallenge.feasible, `ResetClockChallenge.scaled, `ResetClockChallenge.eliminate, `ResetClockChallenge.time_order, `ResetClockChallenge.smallest, `ResetClockChallenge.loss, `ResetClockChallenge.largest, `ResetClockChallenge.interpolate, `ResetClockChallenge.between, `ResetClockChallenge.sharp, `ResetClockChallenge.endpoints, `ResetClockChallenge.dates, `ResetClockChallenge.certify, `ResetClockChallenge.albInputs, `ResetClockChallenge.albBounds, `ResetClockChallenge.afpInputs, `ResetClockChallenge.afpBounds, `ResetClockChallenge.human_pair, `ResetClockChallenge.ratio, `ResetClockChallenge.stationarity, `ResetClockChallenge.asymmetry, `ResetClockChallenge.badPool, `ResetClockChallenge.bovineTable, `ResetClockChallenge.humanTable, `ResetClockChallenge.calibrationChange]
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
