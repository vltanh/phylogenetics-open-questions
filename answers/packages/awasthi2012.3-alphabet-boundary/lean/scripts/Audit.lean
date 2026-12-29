module
public meta import Lean.Elab.Command
import all TernaryTree.Budget
import all TernaryTree.Cuts
import all TernaryTree.Decode
import all TernaryTree.Defs
import all TernaryTree.Final
import all TernaryTree.Ports
import all TernaryTree.Route
import all TernaryTree.Sep
import all TernaryTree.Shape
import all TernaryTree.Witness
import all TernaryTree.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TernaryTree.Budget, `TernaryTree.Cuts, `TernaryTree.Decode, `TernaryTree.Defs, `TernaryTree.Final, `TernaryTree.Ports, `TernaryTree.Route, `TernaryTree.Sep, `TernaryTree.Shape, `TernaryTree.Witness, `TernaryTree.Solution]
  let required : List Name := [`TernaryTreeChallenge.exclude, `TernaryTreeChallenge.descend, `TernaryTreeChallenge.witness, `TernaryTreeChallenge.gap_shape, `TernaryTreeChallenge.gap_hit, `TernaryTreeChallenge.group_hit, `TernaryTreeChallenge.separator, `TernaryTreeChallenge.palette, `TernaryTreeChallenge.nested, `TernaryTreeChallenge.separate, `TernaryTreeChallenge.least_exists, `TernaryTreeChallenge.switch, `TernaryTreeChallenge.side, `TernaryTreeChallenge.branch, `TernaryTreeChallenge.disconnect, `TernaryTreeChallenge.price, `TernaryTreeChallenge.channel, `TernaryTreeChallenge.obstruction_budget, `TernaryTreeChallenge.quadratic, `TernaryTreeChallenge.projection, `TernaryTreeChallenge.replication, `TernaryTreeChallenge.threshold, `TernaryTreeChallenge.amplify, `TernaryTreeChallenge.choices, `TernaryTreeChallenge.blocks, `TernaryTreeChallenge.amplify_lower, `TernaryTreeChallenge.diagonal, `TernaryTreeChallenge.decode, `TernaryTreeChallenge.search_bound]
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
