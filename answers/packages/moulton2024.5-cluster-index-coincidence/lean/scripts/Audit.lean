module
public meta import Lean.Elab.Command
import all ClusterCoincidence.Defs
import all ClusterCoincidence.Main
import all ClusterCoincidence.Examples
import all ClusterCoincidence.Markov
import all ClusterCoincidence.Flow
import all ClusterCoincidence.Transport
import all ClusterCoincidence.RankThree
import all ClusterCoincidence.Solution

open Lean Elab Command
namespace Audit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def targets : List Name :=
  [``ClusterCoincidenceChallenge.arity_pos,
   ``ClusterCoincidenceChallenge.esCoeff_unique,
   ``ClusterCoincidenceChallenge.esCoeff_support,
   ``ClusterCoincidenceChallenge.esCoeff_source_cases,
   ``ClusterCoincidenceChallenge.coefficients_iff_balanced,
   ``ClusterCoincidenceChallenge.positive_scores_iff_balanced,
   ``ClusterCoincidenceChallenge.unit_or_bump_witness,
   ``ClusterCoincidenceChallenge.positive_score_witness,
   ``ClusterCoincidenceChallenge.uniform_complete,
   ``ClusterCoincidenceChallenge.es_complete,
   ``ClusterCoincidenceChallenge.discrepancy_sum_zero,
   ``ClusterCoincidenceChallenge.uniform_singleton,
   ``ClusterCoincidenceChallenge.es_singleton,
   ``ClusterCoincidenceChallenge.score_singletonAdjust,
   ``ClusterCoincidenceChallenge.calibration_positive,
   ``ClusterCoincidenceChallenge.exists_gap_of_zero_sum,
   ``ClusterCoincidenceChallenge.calibrated_reversal,
   ``ClusterCoincidenceChallenge.positive_ranking_reversal,
   ``ClusterCoincidenceChallenge.universal_rankings_iff_balanced,
   ``ClusterCoincidenceChallenge.cancellation_valid,
   ``ClusterCoincidenceChallenge.cancellation_singletons,
   ``ClusterCoincidenceChallenge.cancellation_recurrenceQ,
   ``ClusterCoincidenceChallenge.cancellation_recurrence,
   ``ClusterCoincidenceChallenge.cancellation_coefficients,
   ``ClusterCoincidenceChallenge.cancellation_scores,
   ``ClusterCoincidenceChallenge.cancellation_not_balanced,
   ``ClusterCoincidenceChallenge.stochastic_nonnegative_stationary,
   ``ClusterCoincidenceChallenge.stationary_on_closed_set,
   ``ClusterCoincidenceChallenge.stochastic_positive_stationary,
   ``ClusterCoincidenceChallenge.stationary_gives_flow,
   ``ClusterCoincidenceChallenge.flow_cut_sum,
   ``ClusterCoincidenceChallenge.no_return_cut,
   ``ClusterCoincidenceChallenge.positive_flow_iff_return,
   ``ClusterCoincidenceChallenge.discrepancy_probability,
   ``ClusterCoincidenceChallenge.one_source_cancellation_iff,
   ``ClusterCoincidenceChallenge.cluster_difference_complete,
   ``ClusterCoincidenceChallenge.score_difference_subtype,
   ``ClusterCoincidenceChallenge.cluster_one_source_iff,
   ``ClusterCoincidenceChallenge.esCoeff_map,
   ``ClusterCoincidenceChallenge.esCoeff_congr_below,
   ``ClusterCoincidenceChallenge.small_recurrenceQ,
   ``ClusterCoincidenceChallenge.small_coefficients,
   ``ClusterCoincidenceChallenge.small_sign_pattern,
   ``ClusterCoincidenceChallenge.small_center_exists,
   ``ClusterCoincidenceChallenge.three_taxon_model,
   ``ClusterCoincidenceChallenge.rank_three_coefficients,
   ``ClusterCoincidenceChallenge.rank_three_one_source,
   ``ClusterCoincidenceChallenge.rank_three_center_exists,
   ``ClusterCoincidenceChallenge.rank_three_weighted_discrepancy,
   ``ClusterCoincidenceChallenge.rank_three_source_center,
   ``ClusterCoincidenceChallenge.rank_three_sources,
   ``ClusterCoincidenceChallenge.rank_three_positive_coincidence]

meta def isLibraryModule (m : Name) : Bool :=
  (`ClusterCoincidence).isPrefixOf m && m != `ClusterCoincidence.Challenge

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- Execute after building. Fail on every dependency outside the permitted standard axioms. -/
elab "#audit" : command => do
  let env ← getEnv
  let names := libraryConstants env
  let mut bad : Array Name := #[]
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!permitted.contains ·) then bad := bad.push n
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!permitted.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Unpermitted axioms in {bad}"
  logInfo m!"Checked {names.size} library declarations and {targets.length} targets."

end Audit
#audit
