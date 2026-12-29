module
public meta import Lean.Elab.Command
import all TreeProjection.Bellman
import all TreeProjection.Bounds
import all TreeProjection.Column
import all TreeProjection.Defs
import all TreeProjection.Diagonal
import all TreeProjection.Grid
import all TreeProjection.Packing
import all TreeProjection.Recursive
import all TreeProjection.Retain
import all TreeProjection.Routes
import all TreeProjection.Select
import all TreeProjection.Star
import all TreeProjection.Tables
import all TreeProjection.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`TreeProjection.Bellman, `TreeProjection.Bounds, `TreeProjection.Column, `TreeProjection.Defs, `TreeProjection.Diagonal, `TreeProjection.Grid, `TreeProjection.Packing, `TreeProjection.Recursive, `TreeProjection.Retain, `TreeProjection.Routes, `TreeProjection.Select, `TreeProjection.Star, `TreeProjection.Tables, `TreeProjection.Solution]
  let required : List Name := [`TreeProjectionChallenge.route_nn, `TreeProjectionChallenge.thru_nn, `TreeProjectionChallenge.project_route, `TreeProjectionChallenge.project_through, `TreeProjectionChallenge.join_route, `TreeProjectionChallenge.retained, `TreeProjectionChallenge.exact_inside, `TreeProjectionChallenge.decomposition, `TreeProjectionChallenge.packing, `TreeProjectionChallenge.exact_cover, `TreeProjectionChallenge.upper_cap, `TreeProjectionChallenge.cap_choice, `TreeProjectionChallenge.restriction, `TreeProjectionChallenge.potentials, `TreeProjectionChallenge.bellman, `TreeProjectionChallenge.exact_table, `TreeProjectionChallenge.intersection, `TreeProjectionChallenge.exact_region, `TreeProjectionChallenge.safe_pass, `TreeProjectionChallenge.recursive_step, `TreeProjectionChallenge.grid_projection, `TreeProjectionChallenge.grid_safe, `TreeProjectionChallenge.glue, `TreeProjectionChallenge.local_load, `TreeProjectionChallenge.once, `TreeProjectionChallenge.message, `TreeProjectionChallenge.maximize, `TreeProjectionChallenge.lazy_optimal, `TreeProjectionChallenge.target, `TreeProjectionChallenge.column_price, `TreeProjectionChallenge.segment_price, `TreeProjectionChallenge.range_bound, `TreeProjectionChallenge.synchronous, `TreeProjectionChallenge.less_unknown, `TreeProjectionChallenge.work_test, `TreeProjectionChallenge.chain_gain, `TreeProjectionChallenge.signed_cap, `TreeProjectionChallenge.dominates, `TreeProjectionChallenge.edge_price, `TreeProjectionChallenge.cube, `TreeProjectionChallenge.indispensable, `TreeProjectionChallenge.all_caps, `TreeProjectionChallenge.through_value]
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
