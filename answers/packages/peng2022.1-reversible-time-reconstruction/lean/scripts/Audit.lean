module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all ReversibleTimes.Defs
import all ReversibleTimes.F81
import all ReversibleTimes.Histories
import all ReversibleTimes.Matrices
import all ReversibleTimes.Model
import all ReversibleTimes.Modes
import all ReversibleTimes.Moments
import all ReversibleTimes.Outgroup
import all ReversibleTimes.Solution

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("prop:pair", ``ReversibleTimesChallenge.exponential_tail),
   ("prop:pair", ``ReversibleTimesChallenge.exponential_finite),
   ("prop:pair", ``ReversibleTimesChallenge.tail_transform),
   ("prop:pair", ``ReversibleTimesChallenge.finite_transform),
   ("prop:pair", ``ReversibleTimesChallenge.pair_history_exact),
   ("lem:triple", ``ReversibleTimesChallenge.triple_history_exact),
   ("thm:modes", ``ReversibleTimesChallenge.pair_mode_pos),
   ("thm:modes", ``ReversibleTimesChallenge.log_pair_mode),
   ("thm:modes", ``ReversibleTimesChallenge.recover_time),
   ("thm:modes", ``ReversibleTimesChallenge.population_bracket),
   ("thm:modes", ``ReversibleTimesChallenge.contrast_from_modes),
   ("thm:modes", ``ReversibleTimesChallenge.contrast_hasDeriv),
   ("thm:modes", ``ReversibleTimesChallenge.contrast_strictMono),
   ("thm:modes", ``ReversibleTimesChallenge.two_modes_identify),
   ("thm:fibre", ``ReversibleTimesChallenge.one_mode_fibre),
   ("thm:fibre", ``ReversibleTimesChallenge.one_mode_shift),
   ("thm:fibre", ``ReversibleTimesChallenge.one_mode_age_differences),
   ("thm:fibre", ``ReversibleTimesChallenge.positive_shift_iff),
   ("thm:fibre", ``ReversibleTimesChallenge.rate_scale_invariance),
   ("prop:pair", ``ReversibleTimesChallenge.integrated_pair_exact),
   ("thm:unknown", ``ReversibleTimesChallenge.log_pair_operator),
   ("thm:unknown", ``ReversibleTimesChallenge.log_pair_difference),
   ("thm:unknown", ``ReversibleTimesChallenge.weighted_rate_smul),
   ("thm:unknown", ``ReversibleTimesChallenge.recover_generator_exact),
   ("thm:unknown", ``ReversibleTimesChallenge.unequal_age_operators),
   ("thm:unknown", ``ReversibleTimesChallenge.unknown_generator_identified),
   ("thm:modes", ``ReversibleTimesChallenge.operator_modes_equal),
   ("thm:fibre", ``ReversibleTimesChallenge.one_rate_operators_iff),
   ("thm:modes", ``ReversibleTimesChallenge.known_generator_parameters_identified),
   ("thm:unknown", ``ReversibleTimesChallenge.unknown_parameters_identified),
   ("prop:pair", ``ReversibleTimesChallenge.gene_pair_semigroup),
   ("prop:pair", ``ReversibleTimesChallenge.gene_pair_marginal),
   ("prop:pair", ``ReversibleTimesChallenge.symmetrize_inverse),
   ("prop:pair", ``ReversibleTimesChallenge.symmetrize_diagonal),
   ("prop:pair", ``ReversibleTimesChallenge.normalized_rate_preserved),
   ("prop:pair", ``ReversibleTimesChallenge.cfc_entry),
   ("prop:pair", ``ReversibleTimesChallenge.integrate_cfc_entry),
   ("prop:pair", ``ReversibleTimesChallenge.pair_density_integrable),
   ("prop:pair", ``ReversibleTimesChallenge.pair_density_integral),
   ("prop:pair", ``ReversibleTimesChallenge.integrated_matrix_entry_integrable),
   ("prop:pair", ``ReversibleTimesChallenge.integrated_matrix_entry),
   ("prop:pair", ``ReversibleTimesChallenge.observed_pair_exact),
   ("prop:pair", ``ReversibleTimesChallenge.observed_pair_marginal),
   ("prop:pair", ``ReversibleTimesChallenge.reversible_pair_marginal),
   ("lem:triple", ``ReversibleTimesChallenge.mean_add),
   ("lem:triple", ``ReversibleTimesChallenge.mean_const_mul),
   ("lem:triple", ``ReversibleTimesChallenge.transport_formula),
   ("lem:triple", ``ReversibleTimesChallenge.transport_centered),
   ("lem:triple", ``ReversibleTimesChallenge.transport_const_mul),
   ("lem:triple", ``ReversibleTimesChallenge.gene_triple_exact),
   ("lem:triple", ``ReversibleTimesChallenge.early_observation_exact),
   ("lem:triple", ``ReversibleTimesChallenge.late_observation_exact),
   ("lem:triple", ``ReversibleTimesChallenge.triple_observation_exact),
   ("thm:closed", ``ReversibleTimesChallenge.indicator_mean),
   ("thm:closed", ``ReversibleTimesChallenge.indicator_second),
   ("thm:closed", ``ReversibleTimesChallenge.indicator_third),
   ("thm:closed", ``ReversibleTimesChallenge.exists_third_contrast),
   ("thm:closed", ``ReversibleTimesChallenge.binary_symmetric_third_zero),
   ("thm:closed", ``ReversibleTimesChallenge.pair_observation_exact),
   ("thm:closed", ``ReversibleTimesChallenge.normalized_pair_observation),
   ("thm:closed", ``ReversibleTimesChallenge.normalized_triple_observation),
   ("thm:closed", ``ReversibleTimesChallenge.triple_mode_pos),
   ("thm:closed", ``ReversibleTimesChallenge.f81_observable_ratio),
   ("thm:closed", ``ReversibleTimesChallenge.f81_ratio_excess),
   ("thm:closed", ``ReversibleTimesChallenge.f81_ratio_gt_one),
   ("thm:closed", ``ReversibleTimesChallenge.f81_population_inverse),
   ("thm:closed", ``ReversibleTimesChallenge.f81_recover_population),
   ("thm:closed", ``ReversibleTimesChallenge.f81_parameters_identified),
   ("thm:closed", ``ReversibleTimesChallenge.f81_data_identified),
   ("thm:fibre", ``ReversibleTimesChallenge.one_rate_spectral_sum),
   ("thm:fibre", ``ReversibleTimesChallenge.one_rate_generator),
   ("thm:fibre", ``ReversibleTimesChallenge.normalized_f81_rate),
   ("thm:fibre", ``ReversibleTimesChallenge.f81_rate_from_normalization),
   ("prop:unfinished", ``ReversibleTimesChallenge.three_survival_exact),
   ("prop:unfinished", ``ReversibleTimesChallenge.unfinished_exact),
   ("prop:unfinished", ``ReversibleTimesChallenge.unfinished_bounds),
   ("prop:unfinished", ``ReversibleTimesChallenge.unfinished_error),
   ("prop:unfinished", ``ReversibleTimesChallenge.separated_after_truncation)]

elab "#verify_results" : command => do
  let env ← getEnv
  let included : List Name := [`ReversibleTimes.Defs,
    `ReversibleTimes.F81,
    `ReversibleTimes.Histories,
    `ReversibleTimes.Matrices,
    `ReversibleTimes.Model,
    `ReversibleTimes.Modes,
    `ReversibleTimes.Moments,
    `ReversibleTimes.Outgroup,
    `ReversibleTimes.Solution]
  let required : List Name := [`ReversibleTimesChallenge.exponential_tail,
    `ReversibleTimesChallenge.exponential_finite,
    `ReversibleTimesChallenge.tail_transform,
    `ReversibleTimesChallenge.finite_transform,
    `ReversibleTimesChallenge.pair_history_exact,
    `ReversibleTimesChallenge.triple_history_exact,
    `ReversibleTimesChallenge.pair_mode_pos,
    `ReversibleTimesChallenge.log_pair_mode,
    `ReversibleTimesChallenge.recover_time,
    `ReversibleTimesChallenge.population_bracket,
    `ReversibleTimesChallenge.contrast_from_modes,
    `ReversibleTimesChallenge.contrast_hasDeriv,
    `ReversibleTimesChallenge.contrast_strictMono,
    `ReversibleTimesChallenge.two_modes_identify,
    `ReversibleTimesChallenge.one_mode_fibre,
    `ReversibleTimesChallenge.one_mode_shift,
    `ReversibleTimesChallenge.one_mode_age_differences,
    `ReversibleTimesChallenge.positive_shift_iff,
    `ReversibleTimesChallenge.rate_scale_invariance,
    `ReversibleTimesChallenge.integrated_pair_exact,
    `ReversibleTimesChallenge.log_pair_operator,
    `ReversibleTimesChallenge.log_pair_difference,
    `ReversibleTimesChallenge.weighted_rate_smul,
    `ReversibleTimesChallenge.recover_generator_exact,
    `ReversibleTimesChallenge.unequal_age_operators,
    `ReversibleTimesChallenge.unknown_generator_identified,
    `ReversibleTimesChallenge.operator_modes_equal,
    `ReversibleTimesChallenge.one_rate_operators_iff,
    `ReversibleTimesChallenge.known_generator_parameters_identified,
    `ReversibleTimesChallenge.unknown_parameters_identified,
    `ReversibleTimesChallenge.gene_pair_semigroup,
    `ReversibleTimesChallenge.gene_pair_marginal,
    `ReversibleTimesChallenge.symmetrize_inverse,
    `ReversibleTimesChallenge.symmetrize_diagonal,
    `ReversibleTimesChallenge.normalized_rate_preserved,
    `ReversibleTimesChallenge.cfc_entry,
    `ReversibleTimesChallenge.integrate_cfc_entry,
    `ReversibleTimesChallenge.pair_density_integrable,
    `ReversibleTimesChallenge.pair_density_integral,
    `ReversibleTimesChallenge.integrated_matrix_entry_integrable,
    `ReversibleTimesChallenge.integrated_matrix_entry,
    `ReversibleTimesChallenge.observed_pair_exact,
    `ReversibleTimesChallenge.observed_pair_marginal,
    `ReversibleTimesChallenge.reversible_pair_marginal,
    `ReversibleTimesChallenge.mean_add,
    `ReversibleTimesChallenge.mean_const_mul,
    `ReversibleTimesChallenge.transport_formula,
    `ReversibleTimesChallenge.transport_centered,
    `ReversibleTimesChallenge.transport_const_mul,
    `ReversibleTimesChallenge.gene_triple_exact,
    `ReversibleTimesChallenge.early_observation_exact,
    `ReversibleTimesChallenge.late_observation_exact,
    `ReversibleTimesChallenge.triple_observation_exact,
    `ReversibleTimesChallenge.indicator_mean,
    `ReversibleTimesChallenge.indicator_second,
    `ReversibleTimesChallenge.indicator_third,
    `ReversibleTimesChallenge.exists_third_contrast,
    `ReversibleTimesChallenge.binary_symmetric_third_zero,
    `ReversibleTimesChallenge.pair_observation_exact,
    `ReversibleTimesChallenge.normalized_pair_observation,
    `ReversibleTimesChallenge.normalized_triple_observation,
    `ReversibleTimesChallenge.triple_mode_pos,
    `ReversibleTimesChallenge.f81_observable_ratio,
    `ReversibleTimesChallenge.f81_ratio_excess,
    `ReversibleTimesChallenge.f81_ratio_gt_one,
    `ReversibleTimesChallenge.f81_population_inverse,
    `ReversibleTimesChallenge.f81_recover_population,
    `ReversibleTimesChallenge.f81_parameters_identified,
    `ReversibleTimesChallenge.f81_data_identified,
    `ReversibleTimesChallenge.one_rate_spectral_sum,
    `ReversibleTimesChallenge.one_rate_generator,
    `ReversibleTimesChallenge.normalized_f81_rate,
    `ReversibleTimesChallenge.f81_rate_from_normalization,
    `ReversibleTimesChallenge.three_survival_exact,
    `ReversibleTimesChallenge.unfinished_exact,
    `ReversibleTimesChallenge.unfinished_bounds,
    `ReversibleTimesChallenge.unfinished_error,
    `ReversibleTimesChallenge.separated_after_truncation]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_results
