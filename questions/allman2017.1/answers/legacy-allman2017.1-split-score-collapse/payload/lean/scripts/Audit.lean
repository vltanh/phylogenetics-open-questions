import SplitCollapse.Solution
import Lean

/-! Run only after compilation is authorized and completed. This file has not been run.
The standalone Solution contains all definitions and proofs. The independent Challenge
must never be imported here. Legacy (non-module) Solution exports its proof terms. -/

open Lean Elab Command

namespace SplitCollapseAudit

def declarations : List Name :=
  [``SplitCollapse.agreement,
   ``SplitCollapse.Separated,
   ``SplitCollapse.sideRows,
   ``SplitCollapse.weightedMatrix,
   ``SplitCollapse.Support,
   ``SplitCollapse.supportMap,
   ``SplitCollapse.supportEquiv,
   ``SplitCollapse.observedMatrix,
   ``SplitCollapse.gram,
   ``SplitCollapse.squaredSpectrum,
   ``SplitCollapse.scoreSq,
   ``SplitCollapse.weightedSpectrum,
   ``SplitCollapse.weightedScoreSq,
   ``SplitCollapse.eventMass,
   ``SplitCollapse.expectation,
   ``SplitCollapse.finiteMarginal,
   ``SplitCollapse.DNA,
   ``SplitCollapse.jc,
   ``SplitCollapse.jcPair,
   ``SplitCollapse.pairMixture,
   ``SplitCollapse.pairAgreement,
   ``SplitCollapse.pairOutput,
   ``SplitCollapse.HasAncestralPairLaw,
   ``SplitCollapse.orderedPairs,
   ``SplitCollapse.collisionCap,
   ``SplitCollapse.momentCap,
   ``SplitCollapse.binaryEdgeFidelity,
   ``SplitCollapse.jcPath,
   ``SplitCollapse.matchProbability,
   ``SplitCollapse.siteAverage,
   ``SplitCollapse.recoveredSide,
   ``SplitCollapse.restriction_eq_iff,
   ``SplitCollapse.separated_restriction_injective,
   ``SplitCollapse.separation_iff_all_restrictions,
   ``SplitCollapse.simultaneous_sides,
   ``SplitCollapse.separation_subsample,
   ``SplitCollapse.ordered_pairs_card,
   ``SplitCollapse.separation_iff_no_ordered_collision,
   ``SplitCollapse.gram_hermitian,
   ``SplitCollapse.squared_spectrum_eigenvalues,
   ``SplitCollapse.weighted_matrix_pullback,
   ``SplitCollapse.observed_matrix_reindex,
   ``SplitCollapse.gram_submatrix_equiv,
   ``SplitCollapse.score_submatrix_equiv,
   ``SplitCollapse.diagonal_gram,
   ``SplitCollapse.diagonal_gram_roots,
   ``SplitCollapse.diagonal_score,
   ``SplitCollapse.observed_score_common,
   ``SplitCollapse.simultaneous_weighted_scores,
   ``SplitCollapse.sort_replicate_real,
   ``SplitCollapse.unit_weight_score,
   ``SplitCollapse.bootstrap_persistence,
   ``SplitCollapse.marginal_expectation,
   ``SplitCollapse.event_mass_nonnegative,
   ``SplitCollapse.event_mass_mono,
   ``SplitCollapse.event_complement,
   ``SplitCollapse.finite_markov,
   ``SplitCollapse.finite_union_bound,
   ``SplitCollapse.finite_union_uniform,
   ``SplitCollapse.bounded_success_on_common_event,
   ``SplitCollapse.many_hypotheses_success,
   ``SplitCollapse.jc_nonnegative,
   ``SplitCollapse.jc_normalized,
   ``SplitCollapse.jc_composition,
   ``SplitCollapse.jc_collision_formula,
   ``SplitCollapse.jc_collision_le,
   ``SplitCollapse.jc_leaf_pair_normalized,
   ``SplitCollapse.jc_leaf_moment,
   ``SplitCollapse.jc_leaf_moment_bound,
   ``SplitCollapse.agreement_power_product,
   ``SplitCollapse.jc_pair_normalized,
   ``SplitCollapse.jc_pair_nonnegative,
   ``SplitCollapse.pair_mixture_probability,
   ``SplitCollapse.conditional_pair_moment,
   ``SplitCollapse.conditional_pair_moment_bound,
   ``SplitCollapse.mixed_pair_moment_bound,
   ``SplitCollapse.ancestral_pair_moment_bound,
   ``SplitCollapse.ancestral_joint_marginal,
   ``SplitCollapse.pair_collision_bound,
   ``SplitCollapse.simultaneous_collision_bound,
   ``SplitCollapse.separation_probability,
   ``SplitCollapse.simultaneous_score_atom,
   ``SplitCollapse.rational_balanced_ratio,
   ``SplitCollapse.homogeneous_balanced_ratio,
   ``SplitCollapse.rational_balanced_separation,
   ``SplitCollapse.two_hypothesis_necessary,
   ``SplitCollapse.exponential_sample_lower_bound,
   ``SplitCollapse.jc_path_product,
   ``SplitCollapse.stationary_pair_match,
   ``SplitCollapse.binary_fidelity_valid,
   ``SplitCollapse.binary_path_product_lower,
   ``SplitCollapse.binary_within_match,
   ``SplitCollapse.binary_cross_match,
   ``SplitCollapse.threshold_separation,
   ``SplitCollapse.central_split_threshold,
   ``SplitCollapse.rational_gap_constants,
   ``SplitCollapse.hoeffding_pair_accuracy,
   ``SplitCollapse.measure_central_split_failure,
   ``SplitCollapse.exponential_budget,
   ``SplitCollapse.logarithmic_central_split_recovery]

def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

elab "#audit_split_collapse" : command => do
  let mut bad : Array Name := #[]
  for n in declarations do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!permitted.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in {bad}"
  logInfo m!"Audited {declarations.length} declarations; standard axioms only."

end SplitCollapseAudit

#audit_split_collapse
