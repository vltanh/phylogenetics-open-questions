module
public meta import Lean.Elab.Command
import all BranchDLT.Bellman
import all BranchDLT.Convex
import all BranchDLT.Costs
import all BranchDLT.Defs
import all BranchDLT.Opt
import all BranchDLT.Orient
import all BranchDLT.Packing
import all BranchDLT.Search
import all BranchDLT.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BranchDLT.Bellman, `BranchDLT.Convex, `BranchDLT.Costs, `BranchDLT.Defs, `BranchDLT.Opt, `BranchDLT.Orient, `BranchDLT.Packing, `BranchDLT.Search, `BranchDLT.Solution]
  let required : List Name := [`BranchDLTChallenge.endpoint, `BranchDLTChallenge.orient, `BranchDLTChallenge.balance, `BranchDLTChallenge.convex, `BranchDLTChallenge.monotoneCapacity, `BranchDLTChallenge.sizeLoad, `BranchDLTChallenge.pack, `BranchDLTChallenge.ancestry, `BranchDLTChallenge.compose, `BranchDLTChallenge.envelope, `BranchDLTChallenge.shared, `BranchDLTChallenge.vertical, `BranchDLTChallenge.horizontal, `BranchDLTChallenge.binary, `BranchDLTChallenge.splitPrice, `BranchDLTChallenge.tighten, `BranchDLTChallenge.searchValue, `BranchDLTChallenge.hardOpt, `BranchDLTChallenge.rise, `BranchDLTChallenge.cut, `BranchDLTChallenge.assignment]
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
