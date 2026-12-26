module
public meta import Lean.Elab.Command
import all InsertionRadius.Align
import all InsertionRadius.Cert
import all InsertionRadius.Clique
import all InsertionRadius.Cuts
import all InsertionRadius.Defs
import all InsertionRadius.Grant
import all InsertionRadius.Metric
import all InsertionRadius.Results
import all InsertionRadius.Reward
import all InsertionRadius.Sample
import all InsertionRadius.Scan
import all InsertionRadius.Search
import all InsertionRadius.Slide
import all InsertionRadius.Strings
import all InsertionRadius.Sync
import all InsertionRadius.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`InsertionRadius.Align, `InsertionRadius.Cert, `InsertionRadius.Clique, `InsertionRadius.Cuts, `InsertionRadius.Defs, `InsertionRadius.Grant, `InsertionRadius.Metric, `InsertionRadius.Results, `InsertionRadius.Reward, `InsertionRadius.Sample, `InsertionRadius.Scan, `InsertionRadius.Search, `InsertionRadius.Slide, `InsertionRadius.Strings, `InsertionRadius.Sync, `InsertionRadius.Solution]
  let required : List Name := [`InsertionRadiusChallenge.candidate_count, `InsertionRadiusChallenge.candidate_insertion, `InsertionRadiusChallenge.preserve_witness, `InsertionRadiusChallenge.decision, `InsertionRadiusChallenge.returned_witness, `InsertionRadiusChallenge.node_bound, `InsertionRadiusChallenge.small_obstruction, `InsertionRadiusChallenge.empty_feasible, `InsertionRadiusChallenge.representative, `InsertionRadiusChallenge.free_window, `InsertionRadiusChallenge.zero_displacement, `InsertionRadiusChallenge.period_cut, `InsertionRadiusChallenge.slide_cost, `InsertionRadiusChallenge.transport_cost, `InsertionRadiusChallenge.center_sample, `InsertionRadiusChallenge.sync_spec, `InsertionRadiusChallenge.center_decision, `InsertionRadiusChallenge.choice_price, `InsertionRadiusChallenge.force_code, `InsertionRadiusChallenge.median_reduction, `InsertionRadiusChallenge.median_radius, `InsertionRadiusChallenge.distinct_rows, `InsertionRadiusChallenge.exact_radius]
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
