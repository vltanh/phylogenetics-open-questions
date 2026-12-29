module
public meta import Lean.Elab.Command
import all FreeEndpoints.Data
import all FreeEndpoints.Defs
import all FreeEndpoints.Examples
import all FreeEndpoints.Fast
import all FreeEndpoints.Forest
import all FreeEndpoints.Optimum
import all FreeEndpoints.Reduction
import all FreeEndpoints.Schedule
import all FreeEndpoints.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`FreeEndpoints.Data, `FreeEndpoints.Defs, `FreeEndpoints.Examples, `FreeEndpoints.Fast, `FreeEndpoints.Forest, `FreeEndpoints.Optimum, `FreeEndpoints.Reduction, `FreeEndpoints.Schedule, `FreeEndpoints.Solution]
  let required : List Name := [`FreeEndpointsChallenge.tables_exact, `FreeEndpointsChallenge.reconstruct_ancestral_columns, `FreeEndpointsChallenge.schedule, `FreeEndpointsChallenge.auxiliary, `FreeEndpointsChallenge.quiet, `FreeEndpointsChallenge.muted_value, `FreeEndpointsChallenge.free_optimum, `FreeEndpointsChallenge.contraction, `FreeEndpointsChallenge.groups_fast, `FreeEndpointsChallenge.folds_fast, `FreeEndpointsChallenge.external_example, `FreeEndpointsChallenge.multiloop_example, `FreeEndpointsChallenge.resource_exponents]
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
