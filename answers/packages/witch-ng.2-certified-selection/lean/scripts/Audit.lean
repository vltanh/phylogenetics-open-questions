module
public meta import Lean.Elab.Command
import all CertifiedSelection.Defs
import all CertifiedSelection.Main
import all CertifiedSelection.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CertifiedSelection.Defs, `CertifiedSelection.Main, `CertifiedSelection.Solution]
  let required : List Name := [`CertifiedSelectionChallenge.path_mass_monotone, `CertifiedSelectionChallenge.envelope_sound, `CertifiedSelectionChallenge.optimistic_rank_sound, `CertifiedSelectionChallenge.minimum_id_lower, `CertifiedSelectionChallenge.top_k_certificate, `CertifiedSelectionChallenge.normalization_cancels, `CertifiedSelectionChallenge.training_counts, `CertifiedSelectionChallenge.training_score_formulas, `CertifiedSelectionChallenge.root_dominates_visible, `CertifiedSelectionChallenge.right_branch_preferred, `CertifiedSelectionChallenge.hidden_beats_root, `CertifiedSelectionChallenge.strict_greedy_failure, `CertifiedSelectionChallenge.greedy_ratio, `CertifiedSelectionChallenge.replicated_branch_preferred, `CertifiedSelectionChallenge.pair_probability_bound, `CertifiedSelectionChallenge.visible_score_bound, `CertifiedSelectionChallenge.fixed_k_loss_bound, `CertifiedSelectionChallenge.early_trace_subset, `CertifiedSelectionChallenge.copies_realize, `CertifiedSelectionChallenge.replicated_tree_failure, `CertifiedSelectionChallenge.search_invariant, `CertifiedSelectionChallenge.search_cost, `CertifiedSelectionChallenge.short_threshold, `CertifiedSelectionChallenge.overlap_formula, `CertifiedSelectionChallenge.shortlist_spec, `CertifiedSelectionChallenge.routing_work, `CertifiedSelectionChallenge.ancestor_selected, `CertifiedSelectionChallenge.retained_hits, `CertifiedSelectionChallenge.consensus_margin, `CertifiedSelectionChallenge.adaptive_work, `CertifiedSelectionChallenge.replacement_mass, `CertifiedSelectionChallenge.consensus_regret, `CertifiedSelectionChallenge.root_selected, `CertifiedSelectionChallenge.regret_attained]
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
