module
public meta import Lean.Elab.Command
import all TrinetOrder.Construction
import all TrinetOrder.Defs
import all TrinetOrder.Dynamic
import all TrinetOrder.Layers
import all TrinetOrder.Tables
import all TrinetOrder.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TrinetOrder.Construction, `TrinetOrder.Defs, `TrinetOrder.Dynamic, `TrinetOrder.Layers, `TrinetOrder.Tables, `TrinetOrder.Solution]
  let required : List Name := [`TrinetOrderChallenge.apart, `TrinetOrderChallenge.layers, `TrinetOrderChallenge.extractModel, `TrinetOrderChallenge.distinct, `TrinetOrderChallenge.rigid, `TrinetOrderChallenge.gate, `TrinetOrderChallenge.transitive, `TrinetOrderChallenge.rises, `TrinetOrderChallenge.encode, `TrinetOrderChallenge.bijection, `TrinetOrderChallenge.route, `TrinetOrderChallenge.decompose, `TrinetOrderChallenge.combine, `TrinetOrderChallenge.alternatives, `TrinetOrderChallenge.cut, `TrinetOrderChallenge.prune, `TrinetOrderChallenge.completeTables, `TrinetOrderChallenge.capacity, `TrinetOrderChallenge.dummy, `TrinetOrderChallenge.intersection, `TrinetOrderChallenge.unsigned, `TrinetOrderChallenge.seed]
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
