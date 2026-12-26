module
public meta import Lean.Elab.Command
import all ReconciliationUncertainty.Defs
import all ReconciliationUncertainty.Cross
import all ReconciliationUncertainty.Local
import all ReconciliationUncertainty.Factor
import all ReconciliationUncertainty.Merge
import all ReconciliationUncertainty.Flow
import all ReconciliationUncertainty.Pair
import all ReconciliationUncertainty.Example
import all ReconciliationUncertainty.GenDefs
import all ReconciliationUncertainty.Gen
import all ReconciliationUncertainty.NoiseDefs
import all ReconciliationUncertainty.Noise
import all ReconciliationUncertainty.Evidence
import all ReconciliationUncertainty.TableDefs
import all ReconciliationUncertainty.Table
import all ReconciliationUncertainty.Decision
import all ReconciliationUncertainty.Main
import all ReconciliationUncertainty.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`ReconciliationUncertainty.Defs, `ReconciliationUncertainty.Cross, `ReconciliationUncertainty.Local, `ReconciliationUncertainty.Factor, `ReconciliationUncertainty.Merge, `ReconciliationUncertainty.Flow, `ReconciliationUncertainty.Pair, `ReconciliationUncertainty.Example, `ReconciliationUncertainty.GenDefs, `ReconciliationUncertainty.Gen, `ReconciliationUncertainty.NoiseDefs, `ReconciliationUncertainty.Noise, `ReconciliationUncertainty.Evidence, `ReconciliationUncertainty.TableDefs, `ReconciliationUncertainty.Table, `ReconciliationUncertainty.Decision, `ReconciliationUncertainty.Main, `ReconciliationUncertainty.Solution]
  let required : List Name := [`ReconciliationUncertaintyChallenge.crossing_exposure, `ReconciliationUncertaintyChallenge.mapping_at_split, `ReconciliationUncertaintyChallenge.spec_at_split, `ReconciliationUncertaintyChallenge.local_event_counts, `ReconciliationUncertaintyChallenge.leaf_duplications, `ReconciliationUncertaintyChallenge.speciation_le_crossings, `ReconciliationUncertaintyChallenge.sister_losses, `ReconciliationUncertaintyChallenge.expected_factorization, `ReconciliationUncertaintyChallenge.merge_optima, `ReconciliationUncertaintyChallenge.certified_optimum, `ReconciliationUncertaintyChallenge.conditional_marginals, `ReconciliationUncertaintyChallenge.conditional_split_marginals, `ReconciliationUncertaintyChallenge.conditional_nonnegative, `ReconciliationUncertaintyChallenge.conditional_normalization, `ReconciliationUncertaintyChallenge.conditional_law_marginals, `ReconciliationUncertaintyChallenge.preserves_split_score, `ReconciliationUncertaintyChallenge.preserves_direct_cost, `ReconciliationUncertaintyChallenge.root_score_residual, `ReconciliationUncertaintyChallenge.direct_cost_residual, `ReconciliationUncertaintyChallenge.preserves_nonsingleton_cost, `ReconciliationUncertaintyChallenge.singleton_stem_gap, `ReconciliationUncertaintyChallenge.preserves_orthology, `ReconciliationUncertaintyChallenge.cost_variance_example, `ReconciliationUncertaintyChallenge.event_totals_cost, `ReconciliationUncertaintyChallenge.pgf_singleton, `ReconciliationUncertaintyChallenge.pgf_stem, `ReconciliationUncertaintyChallenge.pgf_join, `ReconciliationUncertaintyChallenge.pgf_expansion, `ReconciliationUncertaintyChallenge.posterior_normalization, `ReconciliationUncertaintyChallenge.posterior_nonnegative, `ReconciliationUncertaintyChallenge.posterior_telescope, `ReconciliationUncertaintyChallenge.call_weight_positive, `ReconciliationUncertaintyChallenge.call_likelihood_ratio, `ReconciliationUncertaintyChallenge.noisy_tree_posterior, `ReconciliationUncertaintyChallenge.noisy_evidence, `ReconciliationUncertaintyChallenge.singleton_evidence, `ReconciliationUncertaintyChallenge.table_law, `ReconciliationUncertaintyChallenge.table_posterior, `ReconciliationUncertaintyChallenge.optimal_decision, `ReconciliationUncertaintyChallenge.risk_of_reports, `ReconciliationUncertaintyChallenge.split_error, `ReconciliationUncertaintyChallenge.stability]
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
