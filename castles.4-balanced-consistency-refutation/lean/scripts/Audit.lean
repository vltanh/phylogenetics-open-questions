import CastlesBias.Solution
import Lean

/-! Run only after compilation is authorized and completed. This file has not been run.
The standalone Solution contains all definitions and proofs. The independent Challenge
must never be imported here. Legacy (non-module) Solution exports its proof terms. -/

open Lean Elab Command

namespace CastlesBiasAudit

def declarations : List Name :=
  [``CastlesBias.Valid,
   ``CastlesBias.survival,
   ``CastlesBias.H,
   ``CastlesBias.x,
   ``CastlesBias.y,
   ``CastlesBias.q,
   ``CastlesBias.D,
   ``CastlesBias.depth,
   ``CastlesBias.trueInternal,
   ``CastlesBias.U,
   ``CastlesBias.deltaInner,
   ``CastlesBias.deltaLeft,
   ``CastlesBias.deltaRight,
   ``CastlesBias.matchProbability,
   ``CastlesBias.trueLengths,
   ``CastlesBias.nonmatchMean,
   ``CastlesBias.meanDifference,
   ``CastlesBias.matchMean,
   ``CastlesBias.taylor,
   ``CastlesBias.codeInternal,
   ``CastlesBias.populationInternal,
   ``CastlesBias.leftBias,
   ``CastlesBias.rightBias,
   ``CastlesBias.populationLengths,
   ``CastlesBias.clipTips,
   ``CastlesBias.biasPolynomial,
   ``CastlesBias.codeTerminal,
   ``CastlesBias.codeLengths,
   ``CastlesBias.scaledRates,
   ``CastlesBias.rayJ,
   ``CastlesBias.rayK,
   ``CastlesBias.rayR,
   ``CastlesBias.rayA,
   ``CastlesBias.rayB,
   ``CastlesBias.rayC,
   ``CastlesBias.positiveRoot,
   ``CastlesBias.threshold,
   ``CastlesBias.witness,
   ``CastlesBias.Gene,
   ``CastlesBias.Channel,
   ``CastlesBias.channel,
   ``CastlesBias.expectedChannel,
   ``CastlesBias.average,
   ``CastlesBias.empiricalMatch,
   ``CastlesBias.empiricalNonmatch,
   ``CastlesBias.empiricalPHat,
   ``CastlesBias.empiricalLengths,
   ``CastlesBias.matchingCount,
   ``CastlesBias.nonmatchingCount,
   ``CastlesBias.authorMatch,
   ``CastlesBias.authorNonmatch,
   ``CastlesBias.authorPHat,
   ``CastlesBias.survival_bounds,
   ``CastlesBias.H_pos,
   ``CastlesBias.survival_tangent,
   ``CastlesBias.q_bounds,
   ``CastlesBias.denominator_pos,
   ``CastlesBias.depth_pos,
   ``CastlesBias.internal_pos,
   ``CastlesBias.U_pos,
   ``CastlesBias.delta_pos,
   ``CastlesBias.matching_probability_bounds,
   ``CastlesBias.q_exp,
   ``CastlesBias.population_log_depth,
   ``CastlesBias.original_internal_formula,
   ``CastlesBias.original_left_formula,
   ``CastlesBias.internal_mean_gap,
   ``CastlesBias.log_two_bounds,
   ``CastlesBias.witness_valid,
   ``CastlesBias.witness_survival,
   ``CastlesBias.witness_values,
   ``CastlesBias.taylor_quadratic,
   ``CastlesBias.taylor_bounds,
   ``CastlesBias.code_internal_eq_taylor,
   ``CastlesBias.taylor_continuous,
   ``CastlesBias.code_internal_tendsto,
   ``CastlesBias.population_code_internal,
   ``CastlesBias.population_terminal_formula,
   ``CastlesBias.population_code_lengths,
   ``CastlesBias.code_lengths_tendsto,
   ``CastlesBias.bias_factorization,
   ``CastlesBias.internal_bias_classification,
   ``CastlesBias.underestimation_witness,
   ``CastlesBias.overestimation_witness,
   ``CastlesBias.terminal_weights_positive,
   ``CastlesBias.correctness_forces_equal_rates,
   ``CastlesBias.homogeneous_bias_formula,
   ``CastlesBias.homogeneous_underestimation,
   ``CastlesBias.no_correct_population_vector,
   ``CastlesBias.internally_correct_has_terminal_error,
   ``CastlesBias.no_correct_clipped_vector,
   ``CastlesBias.wrong_ae_limit_not_in_probability,
   ``CastlesBias.scaled_valid,
   ``CastlesBias.ray_basic_positive,
   ``CastlesBias.directional_deficit_pos,
   ``CastlesBias.ray_coefficients_positive,
   ``CastlesBias.ray_polynomial,
   ``CastlesBias.positive_root_laws,
   ``CastlesBias.quadratic_signs,
   ``CastlesBias.exact_rate_threshold,
   ``CastlesBias.ray_estimate_envelope,
   ``CastlesBias.channel_measurable,
   ``CastlesBias.normalized_ratio,
   ``CastlesBias.normalized_nonmatch_ratio,
   ``CastlesBias.pseudocount_identity,
   ``CastlesBias.boolean_count_complement,
   ``CastlesBias.empirical_eq_author,
   ``CastlesBias.eventually_positive_counts,
   ``CastlesBias.iid_channels_strong_law,
   ``CastlesBias.conditional_means_and_pseudocount_tendsto,
   ``CastlesBias.eventually_regular_code_domain,
   ``CastlesBias.original_castles_ae_limit,
   ``CastlesBias.original_castles_inconsistent,
   ``CastlesBias.clipped_castles_inconsistent]

def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

elab "#audit_castles_bias" : command => do
  let mut bad : Array Name := #[]
  for n in declarations do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
    if axs.any (!permitted.contains ·) then bad := bad.push n
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in {bad}"
  logInfo m!"Audited {declarations.length} declarations; standard axioms only."

end CastlesBiasAudit

#audit_castles_bias
