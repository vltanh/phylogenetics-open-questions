module

public meta import Lean.Elab.Command
import all LikelihoodRefinement.Defs
import all LikelihoodRefinement.Verified

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    `LikelihoodRefinement.sum_transition,
    `LikelihoodRefinement.transition_nonneg,
    `LikelihoodRefinement.unobserved_branch,
    `LikelihoodRefinement.independent_set_of_score_identity,
    `LikelihoodRefinement.realize_independent_set_of_score_identity,
    `LikelihoodRefinement.short_order_of_bounds,
    `LikelihoodRefinement.uniform_short_bounds,
    `LikelihoodRefinement.short_preserves_strict_order,
    `LikelihoodRefinement.constant_site_controls_edge_path,
    `LikelihoodRefinement.sparse_score_identity,
    `LikelihoodRefinement.sparse_independent_set_extraction,
    `LikelihoodRefinement.sparse_independent_set_realization]
  let mut seen : NameSet := {}
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`LikelihoodRefinement).isPrefixOf moduleName then
      for declaration in moduleData.constNames do
        unless seen.contains declaration do
          seen := seen.insert declaration
          for axiomName in ← liftCoreM (collectAxioms declaration) do
            unless allowed.contains axiomName do
              throwError m!"{declaration} uses {axiomName}"
  for target in targets do
    unless seen.contains target do throwError m!"Missing target {target}"
  logInfo "The verified likelihood-refinement library uses only the standard Lean axioms."
