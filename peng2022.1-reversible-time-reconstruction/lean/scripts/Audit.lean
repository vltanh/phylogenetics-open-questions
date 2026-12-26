module
public meta import Lean.Elab.Command
import all ReversibleTimes.Defs
import all ReversibleTimes.Histories
import all ReversibleTimes.Modes
import all ReversibleTimes.Matrices
import all ReversibleTimes.Model
import all ReversibleTimes.Moments
import all ReversibleTimes.F81
import all ReversibleTimes.Solution

open Lean Elab Command
namespace ReversibleAudit
meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def selected : List Name := [
  ``ReversibleTimes.exponential_tail,
  ``ReversibleTimesChallenge.exponential_tail,
  ``ReversibleTimes.exponential_finite,
  ``ReversibleTimesChallenge.exponential_finite,
  ``ReversibleTimes.tail_transform,
  ``ReversibleTimesChallenge.tail_transform,
  ``ReversibleTimes.finite_transform,
  ``ReversibleTimesChallenge.finite_transform,
  ``ReversibleTimes.pair_history_exact,
  ``ReversibleTimesChallenge.pair_history_exact,
  ``ReversibleTimes.triple_history_exact,
  ``ReversibleTimesChallenge.triple_history_exact,
  ``ReversibleTimes.pair_mode_pos,
  ``ReversibleTimesChallenge.pair_mode_pos,
  ``ReversibleTimes.log_pair_mode,
  ``ReversibleTimesChallenge.log_pair_mode,
  ``ReversibleTimes.recover_time,
  ``ReversibleTimesChallenge.recover_time,
  ``ReversibleTimes.population_bracket,
  ``ReversibleTimesChallenge.population_bracket,
  ``ReversibleTimes.contrast_from_modes,
  ``ReversibleTimesChallenge.contrast_from_modes,
  ``ReversibleTimes.contrast_hasDeriv,
  ``ReversibleTimesChallenge.contrast_hasDeriv,
  ``ReversibleTimes.contrast_strictMono,
  ``ReversibleTimesChallenge.contrast_strictMono,
  ``ReversibleTimes.two_modes_identify,
  ``ReversibleTimesChallenge.two_modes_identify,
  ``ReversibleTimes.one_mode_fibre,
  ``ReversibleTimesChallenge.one_mode_fibre,
  ``ReversibleTimes.one_mode_shift,
  ``ReversibleTimesChallenge.one_mode_shift,
  ``ReversibleTimes.one_mode_age_differences,
  ``ReversibleTimesChallenge.one_mode_age_differences,
  ``ReversibleTimes.positive_shift_iff,
  ``ReversibleTimesChallenge.positive_shift_iff,
  ``ReversibleTimes.rate_scale_invariance,
  ``ReversibleTimesChallenge.rate_scale_invariance,
  ``ReversibleTimes.integrated_pair_exact,
  ``ReversibleTimesChallenge.integrated_pair_exact,
  ``ReversibleTimes.log_pair_operator,
  ``ReversibleTimesChallenge.log_pair_operator,
  ``ReversibleTimes.log_pair_difference,
  ``ReversibleTimesChallenge.log_pair_difference,
  ``ReversibleTimes.weighted_rate_smul,
  ``ReversibleTimesChallenge.weighted_rate_smul,
  ``ReversibleTimes.recover_generator_exact,
  ``ReversibleTimesChallenge.recover_generator_exact,
  ``ReversibleTimes.unequal_age_operators,
  ``ReversibleTimesChallenge.unequal_age_operators,
  ``ReversibleTimes.unknown_generator_identified,
  ``ReversibleTimesChallenge.unknown_generator_identified,
  ``ReversibleTimes.operator_modes_equal,
  ``ReversibleTimesChallenge.operator_modes_equal,
  ``ReversibleTimes.one_rate_operators_iff,
  ``ReversibleTimesChallenge.one_rate_operators_iff,
  ``ReversibleTimes.known_generator_parameters_identified,
  ``ReversibleTimesChallenge.known_generator_parameters_identified,
  ``ReversibleTimes.unknown_parameters_identified,
  ``ReversibleTimesChallenge.unknown_parameters_identified,
  ``ReversibleTimes.gene_pair_semigroup,
  ``ReversibleTimesChallenge.gene_pair_semigroup,
  ``ReversibleTimes.gene_pair_marginal,
  ``ReversibleTimesChallenge.gene_pair_marginal,
  ``ReversibleTimes.symmetrize_inverse,
  ``ReversibleTimesChallenge.symmetrize_inverse,
  ``ReversibleTimes.symmetrize_diagonal,
  ``ReversibleTimesChallenge.symmetrize_diagonal,
  ``ReversibleTimes.normalized_rate_preserved,
  ``ReversibleTimesChallenge.normalized_rate_preserved,
  ``ReversibleTimes.cfc_entry,
  ``ReversibleTimesChallenge.cfc_entry,
  ``ReversibleTimes.integrate_cfc_entry,
  ``ReversibleTimesChallenge.integrate_cfc_entry,
  ``ReversibleTimes.pair_density_integrable,
  ``ReversibleTimesChallenge.pair_density_integrable,
  ``ReversibleTimes.pair_density_integral,
  ``ReversibleTimesChallenge.pair_density_integral,
  ``ReversibleTimes.integrated_matrix_entry_integrable,
  ``ReversibleTimesChallenge.integrated_matrix_entry_integrable,
  ``ReversibleTimes.integrated_matrix_entry,
  ``ReversibleTimesChallenge.integrated_matrix_entry,
  ``ReversibleTimes.observed_pair_exact,
  ``ReversibleTimesChallenge.observed_pair_exact,
  ``ReversibleTimes.observed_pair_marginal,
  ``ReversibleTimesChallenge.observed_pair_marginal,
  ``ReversibleTimes.reversible_pair_marginal,
  ``ReversibleTimesChallenge.reversible_pair_marginal,
  ``ReversibleTimes.mean_add,
  ``ReversibleTimesChallenge.mean_add,
  ``ReversibleTimes.mean_const_mul,
  ``ReversibleTimesChallenge.mean_const_mul,
  ``ReversibleTimes.transport_formula,
  ``ReversibleTimesChallenge.transport_formula,
  ``ReversibleTimes.transport_centered,
  ``ReversibleTimesChallenge.transport_centered,
  ``ReversibleTimes.transport_const_mul,
  ``ReversibleTimesChallenge.transport_const_mul,
  ``ReversibleTimes.gene_triple_exact,
  ``ReversibleTimesChallenge.gene_triple_exact,
  ``ReversibleTimes.early_observation_exact,
  ``ReversibleTimesChallenge.early_observation_exact,
  ``ReversibleTimes.late_observation_exact,
  ``ReversibleTimesChallenge.late_observation_exact,
  ``ReversibleTimes.triple_observation_exact,
  ``ReversibleTimesChallenge.triple_observation_exact,
  ``ReversibleTimes.indicator_mean,
  ``ReversibleTimesChallenge.indicator_mean,
  ``ReversibleTimes.indicator_second,
  ``ReversibleTimesChallenge.indicator_second,
  ``ReversibleTimes.indicator_third,
  ``ReversibleTimesChallenge.indicator_third,
  ``ReversibleTimes.exists_third_contrast,
  ``ReversibleTimesChallenge.exists_third_contrast,
  ``ReversibleTimes.binary_symmetric_third_zero,
  ``ReversibleTimesChallenge.binary_symmetric_third_zero,
  ``ReversibleTimes.pair_observation_exact,
  ``ReversibleTimesChallenge.pair_observation_exact,
  ``ReversibleTimes.normalized_pair_observation,
  ``ReversibleTimesChallenge.normalized_pair_observation,
  ``ReversibleTimes.normalized_triple_observation,
  ``ReversibleTimesChallenge.normalized_triple_observation,
  ``ReversibleTimes.triple_mode_pos,
  ``ReversibleTimesChallenge.triple_mode_pos,
  ``ReversibleTimes.f81_observable_ratio,
  ``ReversibleTimesChallenge.f81_observable_ratio,
  ``ReversibleTimes.f81_ratio_excess,
  ``ReversibleTimesChallenge.f81_ratio_excess,
  ``ReversibleTimes.f81_ratio_gt_one,
  ``ReversibleTimesChallenge.f81_ratio_gt_one,
  ``ReversibleTimes.f81_population_inverse,
  ``ReversibleTimesChallenge.f81_population_inverse,
  ``ReversibleTimes.f81_recover_population,
  ``ReversibleTimesChallenge.f81_recover_population,
  ``ReversibleTimes.f81_parameters_identified,
  ``ReversibleTimesChallenge.f81_parameters_identified,
  ``ReversibleTimes.f81_data_identified,
  ``ReversibleTimesChallenge.f81_data_identified,
  ``ReversibleTimes.one_rate_spectral_sum,
  ``ReversibleTimesChallenge.one_rate_spectral_sum,
  ``ReversibleTimes.one_rate_generator,
  ``ReversibleTimesChallenge.one_rate_generator,
  ``ReversibleTimes.normalized_f81_rate,
  ``ReversibleTimesChallenge.normalized_f81_rate,
  ``ReversibleTimes.f81_rate_from_normalization,
  ``ReversibleTimesChallenge.f81_rate_from_normalization
]
elab "#auditReversible" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`ReversibleTimes).isPrefixOf m && m != `ReversibleTimes.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all (allowed.contains ·) do
          throwError m!"Forbidden axiom dependency for {c}: {axs}"
        checked := checked.insert c
  for n in selected do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Forbidden axiom dependency for {n}: {axs}"
    let names := ", ".intercalate (axs.toList.map toString)
    logInfo s!"'{n}' depends on axioms: [{names}]"
  logInfo s!"Enforced axiom allowlist for {checked.size} library declarations and {selected.length} selected targets."
end ReversibleAudit
#auditReversible
