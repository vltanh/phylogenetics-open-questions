module
public meta import Lean.Elab.Command
import all HogewegCycle.Checked
import all HogewegCycle.Defs
import all HogewegCycle.Guard
import all HogewegCycle.Main
import all HogewegCycle.Progressive
import all HogewegCycle.Prune
import all HogewegCycle.Rules
import all HogewegCycle.Updates
import all HogewegCycle.Weighted
import all HogewegCycle.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`HogewegCycle.Checked, `HogewegCycle.Defs, `HogewegCycle.Guard, `HogewegCycle.Main, `HogewegCycle.Progressive, `HogewegCycle.Prune, `HogewegCycle.Rules, `HogewegCycle.Updates, `HogewegCycle.Weighted, `HogewegCycle.Solution]
  let required : List Name := [`HogewegCycleChallenge.rankBound, `HogewegCycleChallenge.window, `HogewegCycleChallenge.guard_forces_alignment, `HogewegCycleChallenge.lower, `HogewegCycleChallenge.upper, `HogewegCycleChallenge.localBound, `HogewegCycleChallenge.totalBound, `HogewegCycleChallenge.keep, `HogewegCycleChallenge.keepRun, `HogewegCycleChallenge.strict_two_cycle, `HogewegCycleChallenge.blocks, `HogewegCycleChallenge.allOptimal, `HogewegCycleChallenge.no_unrooted_fixed_point, `HogewegCycleChallenge.distinctSplits, `HogewegCycleChallenge.table, `HogewegCycleChallenge.mismatch, `HogewegCycleChallenge.unweighted, `HogewegCycleChallenge.noUnweighted, `HogewegCycleChallenge.gapMargin, `HogewegCycleChallenge.scoreMargin]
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
