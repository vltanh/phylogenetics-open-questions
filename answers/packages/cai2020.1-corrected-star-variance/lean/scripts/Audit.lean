module
public meta import Lean.Elab.Command
import all StarVariance
import all StarVariance.Blocks
import all StarVariance.Contrast
import all StarVariance.Defs
import all StarVariance.Energy
import all StarVariance.Flow
import all StarVariance.FlowDefs
import all StarVariance.Main
import all StarVariance.Mass
import all StarVariance.Moments
import all StarVariance.Observable
import all StarVariance.ObservableDefs
import all StarVariance.Recursion
import all StarVariance.Repeat
import all StarVariance.ScoreDefs
import all StarVariance.Series
import all StarVariance.SeriesDefs
import all StarVariance.Solution
import all StarVariance.Tails
import all StarVariance.TestDefs
import all StarVariance.TwoDeme
import all StarVariance.TwoDemeDefs
import all StarVariance.Witness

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
  [("thm:moments", ``StarVariance.expect_sum),
   ("thm:moments", ``StarVariance.expect_add),
   ("thm:moments", ``StarVariance.expect_smul),
   ("thm:moments", ``StarVariance.expect_const),
   ("thm:moments", ``StarVariance.expect_center_square),
   ("thm:moments", ``StarVariance.indicator_sum_mean),
   ("thm:moments", ``StarVariance.indicator_sum_second),
   ("thm:moments", ``StarVariance.finite_indicator_variance),
   ("thm:moments", ``StarVariance.finite_indicator_biased_second),
   ("thm:tables", ``StarVariance.overlap0_counts),
   ("thm:tables", ``StarVariance.overlap1_counts),
   ("thm:tables", ``StarVariance.overlap2_counts),
   ("thm:tables", ``StarVariance.overlap3_counts),
   ("thm:tables", ``StarVariance.history_totals),
   ("thm:tables", ``StarVariance.overlap0_law),
   ("thm:tables", ``StarVariance.overlap1_law),
   ("thm:tables", ``StarVariance.overlap2_law),
   ("thm:tables", ``StarVariance.overlap3_law),
   ("thm:tables", ``StarVariance.source_overlap2_incorrect),
   ("thm:tables", ``StarVariance.source_overlap3_incorrect),
   ("thm:tables", ``StarVariance.joint2_rows),
   ("thm:tables", ``StarVariance.joint3_rows),
   ("thm:tables", ``StarVariance.joint2_nonneg),
   ("thm:tables", ``StarVariance.joint3_nonneg),
   ("thm:spectrum", ``StarVariance.marginal_eigenvectors),
   ("thm:spectrum", ``StarVariance.overlap2_eigenvectors),
   ("thm:spectrum", ``StarVariance.overlap3_eigenvectors),
   ("thm:spectrum", ``StarVariance.contrast_geometry),
   ("thm:spectrum", ``StarVariance.canonical_correlations),
   ("thm:spectrum", ``StarVariance.overlap2_flag_factorization),
   ("thm:spectrum", ``StarVariance.overlap3_refresh_factorization),
   ("thm:counts", ``StarVariance.singleWalk_const),
   ("thm:counts", ``StarVariance.pairWalk_const),
   ("thm:counts", ``StarVariance.pairWalk_add),
   ("thm:counts", ``StarVariance.pairWalk_nonneg),
   ("thm:counts", ``StarVariance.pairWalk_marginal),
   ("thm:counts", ``StarVariance.pairWalk_product),
   ("thm:counts", ``StarVariance.independent_outliers),
   ("thm:counts", ``StarVariance.overlap2_marginal),
   ("thm:counts", ``StarVariance.overlap3_marginal),
   ("thm:counts", ``StarVariance.overlap3_refresh_step),
   ("thm:counts", ``StarVariance.pearson_symmetric),
   ("thm:counts", ``StarVariance.g_symmetric),
   ("thm:counts", ``StarVariance.three_locus_g_rule),
   ("thm:counts", ``StarVariance.three_locus_pearson_iff),
   ("thm:counts", ``StarVariance.published_g_three_locus_mean),
   ("thm:counts", ``StarVariance.published_g_three_locus_joint),
   ("thm:counts", ``StarVariance.three_locus_mean),
   ("thm:counts", ``StarVariance.three_locus_pair2),
   ("thm:counts", ``StarVariance.three_locus_pair3),
   ("thm:moments", ``StarVariance.second_moment_decomposition),
   ("thm:moments", ``StarVariance.normalized_second_moment),
   ("thm:moments", ``StarVariance.calibrated_variance),
   ("thm:spectrum", ``StarVariance.first_series_coefficient_gaps),
   ("thm:deme", ``StarVariance.six_leaf_orbit_sizes),
   ("thm:deme", ``StarVariance.six_leaf_balanced_pair_counts),
   ("thm:deme", ``StarVariance.six_leaf_caterpillar_pair_counts),
   ("thm:deme", ``StarVariance.two_deme_certificates),
   ("thm:deme", ``StarVariance.two_deme_coefficients),
   ("thm:deme", ``StarVariance.two_deme_polynomial),
   ("thm:deme", ``StarVariance.balanced_mass_gap),
   ("thm:deme", ``StarVariance.finite_time_witness),
   ("thm:deme", ``StarVariance.exchangeable_shape_mixture),
   ("thm:deme", ``StarVariance.star_correlation_joint),
   ("thm:deme", ``StarVariance.correlation_eigenvectors),
   ("thm:finitecounter", ``StarVariance.three_locus_joint_general),
   ("thm:finitecounter", ``StarVariance.three_locus_joint_correlation),
   ("thm:finitecounter", ``StarVariance.three_locus_joint_gap),
   ("thm:finitecounter", ``StarVariance.finite_outlier_variance_gap),
   ("thm:finitecounter", ``StarVariance.finite_outlier_variance_strict),
   ("thm:finitecounter", ``StarVariance.finite_outlier_biased_second_strict),
   ("thm:finitecounter", ``StarVariance.published_g_variance_gap),
   ("thm:finitecounter", ``StarVariance.six_leaf_gene_codes),
   ("thm:finitecounter", ``StarVariance.six_leaf_gene_codes_nodup),
   ("thm:finitecounter", ``StarVariance.star_gene_weight_total),
   ("thm:finitecounter", ``StarVariance.deme_gene_weight_total),
   ("thm:finitecounter", ``StarVariance.star_full_second_numerator),
   ("thm:finitecounter", ``StarVariance.deme_full_second_numerator),
   ("thm:finitecounter", ``StarVariance.actual_second_moment_gap),
   ("thm:finitecounter", ``StarVariance.actual_second_moment_strict),
   ("thm:finitecounter", ``StarVariance.all_taxa_gap_scaling),
   ("thm:finitecounter", ``StarVariance.star_full_first_numerator),
   ("thm:finitecounter", ``StarVariance.deme_full_first_numerator),
   ("thm:finitecounter", ``StarVariance.actual_means_agree),
   ("thm:finitecounter", ``StarVariance.actual_variance_gap),
   ("thm:finitecounter", ``StarVariance.actual_variance_strict),
   ("thm:finitecounter", ``StarVariance.all_taxa_table_variance_strict),
   ("thm:series", ``StarVariance.hermiteTerm_nonneg),
   ("thm:series", ``StarVariance.hermiteTerm_mono),
   ("thm:series", ``StarVariance.hermiteTerm_zero),
   ("thm:series", ``StarVariance.hermite_series_gap),
   ("thm:series", ``StarVariance.hermite_series_strict),
   ("thm:series", ``StarVariance.radial_tail_certificate),
   ("thm:flow", ``StarVariance.unique_curve),
   ("thm:flow", ``StarVariance.forest_solution),
   ("thm:scores", ``StarVariance.rank_one_step),
   ("thm:scores", ``StarVariance.score_step),
   ("thm:energy", ``StarVariance.mean_le_couple),
   ("thm:energy", ``StarVariance.first_bound),
   ("thm:energy", ``StarVariance.energy_bound),
   ("thm:energy", ``StarVariance.energy_gap),
   ("thm:contrast", ``StarVariance.radial_score),
   ("thm:contrast", ``StarVariance.pearson_lower),
   ("thm:blocks", ``StarVariance.moments),
   ("thm:blocks", ``StarVariance.tail_mass),
   ("thm:repeat", ``StarVariance.independent_blocks),
   ("thm:mass", ``StarVariance.positive_mass),
   ("thm:tail", ``StarVariance.cutoff_interval),
   ("thm:tail", ``StarVariance.threshold_signal),
   ("thm:tail", ``StarVariance.pearson_gap),
   ("thm:tail", ``StarVariance.uniform_gap),
   ("thm:flow", ``StarVariance.continuous_law),
   ("thm:flow", ``StarVariance.at_log_three),
   ("thm:separation", ``StarVariance.separation),
   ("thm:separation", ``StarVariance.limiting_variance),
   ("thm:observed", ``StarVariance.measured_table),
   ("thm:observed", ``StarVariance.observed_gap)]

elab "#verify_starvariance" : command => do
  let env ← getEnv
  let included : List Name := [`StarVariance, `StarVariance.Blocks, `StarVariance.Contrast, `StarVariance.Defs, `StarVariance.Energy, `StarVariance.Flow, `StarVariance.FlowDefs, `StarVariance.Main, `StarVariance.Mass, `StarVariance.Moments, `StarVariance.Observable, `StarVariance.ObservableDefs, `StarVariance.Recursion, `StarVariance.Repeat, `StarVariance.ScoreDefs, `StarVariance.Series, `StarVariance.SeriesDefs, `StarVariance.Solution, `StarVariance.Tails, `StarVariance.TestDefs, `StarVariance.TwoDeme, `StarVariance.TwoDemeDefs, `StarVariance.Witness]
  let required : List Name := [`StarVarianceChallenge.expect_sum, `StarVarianceChallenge.expect_add, `StarVarianceChallenge.expect_smul, `StarVarianceChallenge.expect_const, `StarVarianceChallenge.expect_center_square, `StarVarianceChallenge.indicator_sum_mean, `StarVarianceChallenge.indicator_sum_second, `StarVarianceChallenge.finite_indicator_variance, `StarVarianceChallenge.finite_indicator_biased_second, `StarVarianceChallenge.overlap0_counts, `StarVarianceChallenge.overlap1_counts, `StarVarianceChallenge.overlap2_counts, `StarVarianceChallenge.overlap3_counts, `StarVarianceChallenge.history_totals, `StarVarianceChallenge.overlap0_law, `StarVarianceChallenge.overlap1_law, `StarVarianceChallenge.overlap2_law, `StarVarianceChallenge.overlap3_law, `StarVarianceChallenge.source_overlap2_incorrect, `StarVarianceChallenge.source_overlap3_incorrect, `StarVarianceChallenge.joint2_rows, `StarVarianceChallenge.joint3_rows, `StarVarianceChallenge.joint2_nonneg, `StarVarianceChallenge.joint3_nonneg, `StarVarianceChallenge.marginal_eigenvectors, `StarVarianceChallenge.overlap2_eigenvectors, `StarVarianceChallenge.overlap3_eigenvectors, `StarVarianceChallenge.contrast_geometry, `StarVarianceChallenge.canonical_correlations, `StarVarianceChallenge.overlap2_flag_factorization, `StarVarianceChallenge.overlap3_refresh_factorization, `StarVarianceChallenge.singleWalk_const, `StarVarianceChallenge.pairWalk_const, `StarVarianceChallenge.pairWalk_add, `StarVarianceChallenge.pairWalk_nonneg, `StarVarianceChallenge.pairWalk_marginal, `StarVarianceChallenge.pairWalk_product, `StarVarianceChallenge.independent_outliers, `StarVarianceChallenge.overlap2_marginal, `StarVarianceChallenge.overlap3_marginal, `StarVarianceChallenge.overlap3_refresh_step, `StarVarianceChallenge.pearson_symmetric, `StarVarianceChallenge.g_symmetric, `StarVarianceChallenge.three_locus_g_rule, `StarVarianceChallenge.three_locus_pearson_iff, `StarVarianceChallenge.published_g_three_locus_mean, `StarVarianceChallenge.published_g_three_locus_joint, `StarVarianceChallenge.three_locus_mean, `StarVarianceChallenge.three_locus_pair2, `StarVarianceChallenge.three_locus_pair3, `StarVarianceChallenge.second_moment_decomposition, `StarVarianceChallenge.normalized_second_moment, `StarVarianceChallenge.calibrated_variance, `StarVarianceChallenge.first_series_coefficient_gaps, `StarVarianceChallenge.six_leaf_orbit_sizes, `StarVarianceChallenge.six_leaf_balanced_pair_counts, `StarVarianceChallenge.six_leaf_caterpillar_pair_counts, `StarVarianceChallenge.two_deme_certificates, `StarVarianceChallenge.two_deme_coefficients, `StarVarianceChallenge.two_deme_polynomial, `StarVarianceChallenge.balanced_mass_gap, `StarVarianceChallenge.finite_time_witness, `StarVarianceChallenge.exchangeable_shape_mixture, `StarVarianceChallenge.star_correlation_joint, `StarVarianceChallenge.correlation_eigenvectors, `StarVarianceChallenge.three_locus_joint_general, `StarVarianceChallenge.three_locus_joint_correlation, `StarVarianceChallenge.three_locus_joint_gap, `StarVarianceChallenge.finite_outlier_variance_gap, `StarVarianceChallenge.finite_outlier_variance_strict, `StarVarianceChallenge.finite_outlier_biased_second_strict, `StarVarianceChallenge.published_g_variance_gap, `StarVarianceChallenge.six_leaf_gene_codes, `StarVarianceChallenge.six_leaf_gene_codes_nodup, `StarVarianceChallenge.star_gene_weight_total, `StarVarianceChallenge.deme_gene_weight_total, `StarVarianceChallenge.star_full_second_numerator, `StarVarianceChallenge.deme_full_second_numerator, `StarVarianceChallenge.actual_second_moment_gap, `StarVarianceChallenge.actual_second_moment_strict, `StarVarianceChallenge.all_taxa_gap_scaling, `StarVarianceChallenge.star_full_first_numerator, `StarVarianceChallenge.deme_full_first_numerator, `StarVarianceChallenge.actual_means_agree, `StarVarianceChallenge.actual_variance_gap, `StarVarianceChallenge.actual_variance_strict, `StarVarianceChallenge.all_taxa_table_variance_strict, `StarVarianceChallenge.hermiteTerm_nonneg, `StarVarianceChallenge.hermiteTerm_mono, `StarVarianceChallenge.hermiteTerm_zero, `StarVarianceChallenge.hermite_series_gap, `StarVarianceChallenge.hermite_series_strict, `StarVarianceChallenge.radial_tail_certificate, `StarVarianceChallenge.unique_curve, `StarVarianceChallenge.forest_solution, `StarVarianceChallenge.rank_one_step, `StarVarianceChallenge.score_step, `StarVarianceChallenge.mean_le_couple, `StarVarianceChallenge.first_bound, `StarVarianceChallenge.energy_bound, `StarVarianceChallenge.energy_gap, `StarVarianceChallenge.radial_score, `StarVarianceChallenge.pearson_lower, `StarVarianceChallenge.moments, `StarVarianceChallenge.tail_mass, `StarVarianceChallenge.independent_blocks, `StarVarianceChallenge.positive_mass, `StarVarianceChallenge.cutoff_interval, `StarVarianceChallenge.threshold_signal, `StarVarianceChallenge.pearson_gap, `StarVarianceChallenge.uniform_gap, `StarVarianceChallenge.continuous_law, `StarVarianceChallenge.at_log_three, `StarVarianceChallenge.separation, `StarVarianceChallenge.limiting_variance, `StarVarianceChallenge.measured_table, `StarVarianceChallenge.observed_gap]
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

#verify_starvariance
