module
public meta import Lean.Elab.Command
import all FairLCS.Adjacent
import all FairLCS.Cover
import all FairLCS.Cube
import all FairLCS.Defs
import all FairLCS.Estimate
import all FairLCS.Main
import all FairLCS.Match
import all FairLCS.Moments
import all FairLCS.Short
import all FairLCS.Spectral
import all FairLCS.Walsh
import all FairLCS.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FairLCS.Adjacent, `FairLCS.Cover, `FairLCS.Cube, `FairLCS.Defs, `FairLCS.Estimate, `FairLCS.Main, `FairLCS.Match, `FairLCS.Moments, `FairLCS.Short, `FairLCS.Spectral, `FairLCS.Walsh, `FairLCS.Solution]
  let required : List Name := [`FairLCSChallenge.parseval, `FairLCSChallenge.flip_energy, `FairLCSChallenge.noOdd, `FairLCSChallenge.pairCoef, `FairLCSChallenge.levelTwo, `FairLCSChallenge.spectral, `FairLCSChallenge.second, `FairLCSChallenge.fourth, `FairLCSChallenge.sixth, `FairLCSChallenge.correlation, `FairLCSChallenge.gap_pos, `FairLCSChallenge.polynomial, `FairLCSChallenge.momentBound, `FairLCSChallenge.numeric, `FairLCSChallenge.localCost, `FairLCSChallenge.close, `FairLCSChallenge.opposite, `FairLCSChallenge.neighbor, `FairLCSChallenge.attain, `FairLCSChallenge.negative, `FairLCSChallenge.single, `FairLCSChallenge.swapCost, `FairLCSChallenge.lipschitz, `FairLCSChallenge.adjacent, `FairLCSChallenge.published, `FairLCSChallenge.improved, `FairLCSChallenge.lengthTwo, `FairLCSChallenge.lengthOne, `FairLCSChallenge.bound]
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
