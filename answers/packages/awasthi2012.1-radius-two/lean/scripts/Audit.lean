module
public meta import Lean.Elab.Command
import all ExcessFlow.Budget
import all ExcessFlow.Cuts
import all ExcessFlow.Defs
import all ExcessFlow.Flow
import all ExcessFlow.Metric
import all ExcessFlow.Pack
import all ExcessFlow.Rate
import all ExcessFlow.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ExcessFlow.Budget, `ExcessFlow.Cuts, `ExcessFlow.Defs, `ExcessFlow.Flow, `ExcessFlow.Metric, `ExcessFlow.Pack, `ExcessFlow.Rate, `ExcessFlow.Solution]
  let required : List Name := [`ExcessFlowChallenge.escape, `ExcessFlowChallenge.charge, `ExcessFlowChallenge.leak_budget, `ExcessFlowChallenge.packed, `ExcessFlowChallenge.nested, `ExcessFlowChallenge.separate, `ExcessFlowChallenge.least_exists, `ExcessFlowChallenge.harmonic_bound, `ExcessFlowChallenge.radius_total, `ExcessFlowChallenge.refinement, `ExcessFlowChallenge.dyadic, `ExcessFlowChallenge.binary_step, `ExcessFlowChallenge.witness_price, `ExcessFlowChallenge.contract, `ExcessFlowChallenge.level, `ExcessFlowChallenge.total, `ExcessFlowChallenge.radius_two, `ExcessFlowChallenge.log_harmonic, `ExcessFlowChallenge.logarithmic, `ExcessFlowChallenge.transversal, `ExcessFlowChallenge.hit_cost, `ExcessFlowChallenge.port_charge, `ExcessFlowChallenge.two_sides]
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
