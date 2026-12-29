module
public meta import Lean.Elab.Command
import all JointArms.Cells
import all JointArms.Contract
import all JointArms.Defs
import all JointArms.Optimum
import all JointArms.Overlap
import all JointArms.Rates
import all JointArms.Search
import all JointArms.Short
import all JointArms.Symmetry
import all JointArms.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`JointArms.Cells, `JointArms.Contract, `JointArms.Defs, `JointArms.Optimum, `JointArms.Overlap, `JointArms.Rates, `JointArms.Search, `JointArms.Short, `JointArms.Symmetry, `JointArms.Solution]
  let required : List Name := [`JointArmsChallenge.splitCherry, `JointArmsChallenge.sameCell, `JointArmsChallenge.joined, `JointArmsChallenge.unrooted, `JointArmsChallenge.rooted, `JointArmsChallenge.trim, `JointArmsChallenge.cutIff, `JointArmsChallenge.shortPath, `JointArmsChallenge.relabel, `JointArmsChallenge.singletonChoice, `JointArmsChallenge.degree, `JointArmsChallenge.meet, `JointArmsChallenge.monotone, `JointArmsChallenge.overlap, `JointArmsChallenge.pay, `JointArmsChallenge.groups, `JointArmsChallenge.parameters, `JointArmsChallenge.simple, `JointArmsChallenge.rootedRate, `JointArmsChallenge.unrootedRate, `JointArmsChallenge.shortRate, `JointArmsChallenge.budgetShift, `JointArmsChallenge.shiftWeight, `JointArmsChallenge.searchBound, `JointArmsChallenge.linearTime, `JointArmsChallenge.restrictValid, `JointArmsChallenge.expandValid, `JointArmsChallenge.restrictOrder, `JointArmsChallenge.expandOrder, `JointArmsChallenge.bestChild, `JointArmsChallenge.startingOrder]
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
