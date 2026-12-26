module
public meta import Lean.Elab.Command
import all WernQuartets.Anchors
import all WernQuartets.Basic
import all WernQuartets.Boundary
import all WernQuartets.Cherry
import all WernQuartets.Classification
import all WernQuartets.Compass
import all WernQuartets.Completion
import all WernQuartets.Conflicts
import all WernQuartets.ContactDefs
import all WernQuartets.Contacts
import all WernQuartets.Defs
import all WernQuartets.Exchange
import all WernQuartets.Extension
import all WernQuartets.Failure
import all WernQuartets.Forced
import all WernQuartets.ForcedChecks
import all WernQuartets.ForcedDefs
import all WernQuartets.Gaps
import all WernQuartets.Junction
import all WernQuartets.LeafRanks
import all WernQuartets.Local
import all WernQuartets.Main
import all WernQuartets.Marks
import all WernQuartets.Median
import all WernQuartets.Optima
import all WernQuartets.Orders
import all WernQuartets.Panels
import all WernQuartets.Paths
import all WernQuartets.Placements
import all WernQuartets.Plans
import all WernQuartets.Ports
import all WernQuartets.Project
import all WernQuartets.Qfm
import all WernQuartets.RealizationDefs
import all WernQuartets.Realize
import all WernQuartets.Refine
import all WernQuartets.Restrict
import all WernQuartets.Rules
import all WernQuartets.Scores
import all WernQuartets.SeedDefs
import all WernQuartets.Selector
import all WernQuartets.SelectorDefs
import all WernQuartets.SelectorLocal
import all WernQuartets.Spine
import all WernQuartets.Splice
import all WernQuartets.Stationary
import all WernQuartets.Supported
import all WernQuartets.Uniform
import all WernQuartets.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`WernQuartets.Anchors, `WernQuartets.Basic, `WernQuartets.Boundary, `WernQuartets.Cherry, `WernQuartets.Classification, `WernQuartets.Compass, `WernQuartets.Completion, `WernQuartets.Conflicts, `WernQuartets.ContactDefs, `WernQuartets.Contacts, `WernQuartets.Defs, `WernQuartets.Exchange, `WernQuartets.Extension, `WernQuartets.Failure, `WernQuartets.Forced, `WernQuartets.ForcedChecks, `WernQuartets.ForcedDefs, `WernQuartets.Gaps, `WernQuartets.Junction, `WernQuartets.LeafRanks, `WernQuartets.Local, `WernQuartets.Main, `WernQuartets.Marks, `WernQuartets.Median, `WernQuartets.Optima, `WernQuartets.Orders, `WernQuartets.Panels, `WernQuartets.Paths, `WernQuartets.Placements, `WernQuartets.Plans, `WernQuartets.Ports, `WernQuartets.Project, `WernQuartets.Qfm, `WernQuartets.RealizationDefs, `WernQuartets.Realize, `WernQuartets.Refine, `WernQuartets.Restrict, `WernQuartets.Rules, `WernQuartets.Scores, `WernQuartets.SeedDefs, `WernQuartets.Selector, `WernQuartets.SelectorDefs, `WernQuartets.SelectorLocal, `WernQuartets.Spine, `WernQuartets.Splice, `WernQuartets.Stationary, `WernQuartets.Supported, `WernQuartets.Uniform, `WernQuartets.Solution]
  let required : List Name := [`WernQuartetsChallenge.local_maximizers, `WernQuartetsChallenge.global_maximizers, `WernQuartetsChallenge.six_cycle_obstruction, `WernQuartetsChallenge.six_cycle_uniform, `WernQuartetsChallenge.genetic_uniform, `WernQuartetsChallenge.completion_count, `WernQuartetsChallenge.direct_contacts, `WernQuartetsChallenge.joint_consistency, `WernQuartetsChallenge.failure_limit, `WernQuartetsChallenge.input_distinct, `WernQuartetsChallenge.root_improvement, `WernQuartetsChallenge.child_improvement, `WernQuartetsChallenge.unmarked_obstruction, `WernQuartetsChallenge.input_sizes, `WernQuartetsChallenge.support_description, `WernQuartetsChallenge.select_genetic, `WernQuartetsChallenge.interior_cut_excluded, `WernQuartetsChallenge.interior_cherry_obstruction, `WernQuartetsChallenge.completable_plan_count, `WernQuartetsChallenge.completion_ratio, `WernQuartetsChallenge.qfm_pass_witness, `WernQuartetsChallenge.direct_recovery, `WernQuartetsChallenge.direct_maximum, `WernQuartetsChallenge.selection_consistency, `WernQuartetsChallenge.qfm_stationary, `WernQuartetsChallenge.qfm_seeds, `WernQuartetsChallenge.six_cycle_limit]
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
