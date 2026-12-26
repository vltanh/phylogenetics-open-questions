module

public meta import Lean.Elab.Command
import all ReachableNJ.Cherry
import all ReachableNJ.Defs
import all ReachableNJ.Force
import all ReachableNJ.Main
import all ReachableNJ.Mate
import all ReachableNJ.Matrix
import all ReachableNJ.Occurrences
import all ReachableNJ.Pairs
import all ReachableNJ.Run
import all ReachableNJ.Schedule
import all ReachableNJ.Trees
import all ReachableNJ.Update
import all ReachableNJ.Solution

/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_reachable_nj" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`ReachableNJChallenge.qScore_pendant, `ReachableNJChallenge.reduce_pendant, `ReachableNJChallenge.forces_expand, `ReachableNJChallenge.strict_metric_realization, `ReachableNJChallenge.disjoint_initial_occurrences, `ReachableNJChallenge.label_transition, `ReachableNJChallenge.first_step_unchanged, `ReachableNJChallenge.nonfirst_step_labels, `ReachableNJChallenge.no_row_contains_both, `ReachableNJChallenge.current_pair_tree, `ReachableNJChallenge.terminal_compatibility_iff, `ReachableNJChallenge.compatible_preimage, `ReachableNJChallenge.initial_compatible, `ReachableNJChallenge.compatible_prefix, `ReachableNJChallenge.first_bad_update, `ReachableNJChallenge.feasible_singleton, `ReachableNJChallenge.feasible_split, `ReachableNJChallenge.private_reduction, `ReachableNJChallenge.exact_progress, `ReachableNJChallenge.exact_lift, `ReachableNJChallenge.compatible_feasible, `ReachableNJChallenge.collapsed_side, `ReachableNJChallenge.collapsed_conflict, `ReachableNJChallenge.pairwise_tree_iff, `ReachableNJChallenge.obstruction_incompatible, `ReachableNJChallenge.allowed_iff_surviving, `ReachableNJChallenge.graft_witness, `ReachableNJChallenge.allowed_iff_siblings, `ReachableNJChallenge.active_compatibility_iff, `ReachableNJChallenge.maximal_run_exists, `ReachableNJChallenge.exact_run_iff, `ReachableNJChallenge.fixed_mate_allowed, `ReachableNJChallenge.fixed_mate_reduction]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ReachableNJ).isPrefixOf m && m != `ReachableNJ.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_reachable_nj
