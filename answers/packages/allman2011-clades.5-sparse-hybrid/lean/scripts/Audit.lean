module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all SparseClades
import all SparseClades.Average
import all SparseClades.Branch
import all SparseClades.CompareDefs
import all SparseClades.Defs
import all SparseClades.Greedy
import all SparseClades.Main
import all SparseClades.Mixture
import all SparseClades.Moments
import all SparseClades.Quartet
import all SparseClades.QuartetDefs
import all SparseClades.Recovery
import all SparseClades.Risk
import all SparseClades.Sampling
import all SparseClades.Sparse
import all SparseClades.Star
import all SparseClades.StarDefs
import all SparseClades.Solution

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
  [("thm:sparse", ``SparseClades.source_term_iff),
   ("lem:error", ``SparseClades.coefficient_abs_le_one),
   ("thm:sparse", ``SparseClades.grouped_identity),
   ("thm:sparse", ``SparseClades.support_reduction),
   ("thm:sparse", ``SparseClades.missing_bucket_zero),
   ("thm:sparse", ``SparseClades.pass_iff_sparse),
   ("lem:error", ``SparseClades.invariant_sub),
   ("lem:error", ``SparseClades.invariant_error_bound),
   ("thm:sparse", ``SparseClades.bucket_count_bound),
   ("thm:sparse", ``SparseClades.coordinate_update_bound),
   ("lem:error", ``SparseClades.empirical_score),
   ("lem:error", ``SparseClades.tree_score_bound),
   ("thm:sparse", ``SparseClades.range_bound_iff),
   ("lem:error", ``SparseClades.sharp_single_clade),
   ("thm:sparse", ``SparseClades.profile_support_bound),
   ("thm:hierarchy", ``SparseClades.compatible_symm),
   ("thm:hierarchy", ``SparseClades.conflict_filter_laminar),
   ("thm:hierarchy", ``SparseClades.conflict_filter_eq),
   ("thm:hierarchy", ``SparseClades.hybrid_laminar),
   ("thm:hierarchy", ``SparseClades.anchors_retained),
   ("thm:recovery", ``SparseClades.threshold_sound),
   ("thm:recovery", ``SparseClades.positive_observed),
   ("thm:recovery", ``SparseClades.zero_passes),
   ("thm:recovery", ``SparseClades.gap_rejects),
   ("thm:recovery", ``SparseClades.preliminary_exact),
   ("thm:recovery", ``SparseClades.hybrid_exact),
   ("cor:support", ``SparseClades.pass_support_iff),
   ("cor:support", ``SparseClades.hybrid_support_eq),
   ("thm:moment", ``SparseClades.simultaneous_second_moment_bound),
   ("thm:average", ``SparseClades.sum_second_moment_identity),
   ("thm:average", ``SparseClades.uncorrelated_sum_bound),
   ("thm:average", ``SparseClades.uncorrelated_average_bound),
   ("thm:moment", ``SparseClades.simultaneous_budget_bound),
   ("lem:star", ``SparseClades.mean_star),
   ("lem:aggregate", ``SparseClades.context_card),
   ("lem:aggregate", ``SparseClades.aggregate_bucket),
   ("lem:aggregate", ``SparseClades.aggregate_invariant),
   ("lem:aggregate", ``SparseClades.residual_lower),
   ("thm:separation", ``SparseClades.crossing_triple),
   ("thm:separation", ``SparseClades.star_separation),
   ("thm:separation", ``SparseClades.star_characterization),
   ("thm:separation", ``SparseClades.star_signal),
   ("lem:early", ``SparseClades.tree_pair_gap),
   ("lem:early", ``SparseClades.early_margin),
   ("thm:floor", ``SparseClades.branch_signal),
   ("thm:uniform", ``SparseClades.uniform_consistency),
   ("thm:uniform", ``SparseClades.uniform_bound),
   ("lem:greedy", ``SparseClades.scan_greedy),
   ("thm:side", ``SparseClades.anomaly_failure),
   ("thm:side", ``SparseClades.protected_exact),
   ("thm:side", ``SparseClades.side_stable),
   ("lem:joint", ``SparseClades.l1_coordinate),
   ("lem:joint", ``SparseClades.hybrid_recovery),
   ("lem:joint", ``SparseClades.joint_recovery),
   ("lem:regular", ``SparseClades.signal_eventually),
   ("lem:regular", ``SparseClades.untied_regular),
   ("lem:regular", ``SparseClades.regular_eventually),
   ("lem:product", ``SparseClades.sample_nonneg),
   ("lem:product", ``SparseClades.sample_unit),
   ("lem:product", ``SparseClades.independent_product),
   ("lem:product", ``SparseClades.centered_cross),
   ("thm:table", ``SparseClades.total_frequency),
   ("thm:table", ``SparseClades.frequency_variance),
   ("thm:table", ``SparseClades.table_second_moment),
   ("thm:finite", ``SparseClades.rate_range),
   ("thm:finite", ``SparseClades.finite_hybrid),
   ("thm:finite", ``SparseClades.finite_comparison),
   ("thm:limit", ``SparseClades.independent_limit),
   ("thm:limit", ``SparseClades.star_consistency),
   ("thm:limit", ``SparseClades.comparison_limit),
   ("thm:mix", ``SparseClades.average_range),
   ("thm:mix", ``SparseClades.mixture_consistency),
   ("thm:mix", ``SparseClades.star_average),
   ("thm:mass", ``SparseClades.anomaly_floor),
   ("thm:mass", ``SparseClades.mixture_gain),
   ("thm:mass", ``SparseClades.mixture_improvement),
   ("thm:prior", ``SparseClades.integrated_limit),
   ("thm:prior", ``SparseClades.predictive_comparison),
   ("thm:prior", ``SparseClades.strict_improvement),
   ("thm:prior", ``SparseClades.majority_criterion),
   ("cor:schedule", ``SparseClades.rational_schedule),
   ("lem:quartet", ``SparseClades.quartet_gap),
   ("lem:quartet", ``SparseClades.only_conflict),
   ("lem:quartet", ``SparseClades.embedded_anomaly),
   ("cor:positive", ``SparseClades.zone_lower_bound),
   ("thm:predictive", ``SparseClades.average_bound),
   ("thm:predictive", ``SparseClades.finite_improvement)]

elab "#verify_hybrid" : command => do
  let env ← getEnv
  let included : List Name := [`SparseClades,
    `SparseClades.Average,
    `SparseClades.Branch,
    `SparseClades.CompareDefs,
    `SparseClades.Defs,
    `SparseClades.Greedy,
    `SparseClades.Main,
    `SparseClades.Mixture,
    `SparseClades.Moments,
    `SparseClades.Quartet,
    `SparseClades.QuartetDefs,
    `SparseClades.Recovery,
    `SparseClades.Risk,
    `SparseClades.Sampling,
    `SparseClades.Sparse,
    `SparseClades.Star,
    `SparseClades.StarDefs,
    `SparseClades.Solution]
  let required : List Name := [`SparseCladesChallenge.source_term_iff,
    `SparseCladesChallenge.coefficient_abs_le_one,
    `SparseCladesChallenge.grouped_identity,
    `SparseCladesChallenge.support_reduction,
    `SparseCladesChallenge.missing_bucket_zero,
    `SparseCladesChallenge.pass_iff_sparse,
    `SparseCladesChallenge.invariant_sub,
    `SparseCladesChallenge.invariant_error_bound,
    `SparseCladesChallenge.bucket_count_bound,
    `SparseCladesChallenge.coordinate_update_bound,
    `SparseCladesChallenge.empirical_score,
    `SparseCladesChallenge.tree_score_bound,
    `SparseCladesChallenge.range_bound_iff,
    `SparseCladesChallenge.sharp_single_clade,
    `SparseCladesChallenge.profile_support_bound,
    `SparseCladesChallenge.compatible_symm,
    `SparseCladesChallenge.conflict_filter_laminar,
    `SparseCladesChallenge.conflict_filter_eq,
    `SparseCladesChallenge.hybrid_laminar,
    `SparseCladesChallenge.anchors_retained,
    `SparseCladesChallenge.threshold_sound,
    `SparseCladesChallenge.positive_observed,
    `SparseCladesChallenge.zero_passes,
    `SparseCladesChallenge.gap_rejects,
    `SparseCladesChallenge.preliminary_exact,
    `SparseCladesChallenge.hybrid_exact,
    `SparseCladesChallenge.pass_support_iff,
    `SparseCladesChallenge.hybrid_support_eq,
    `SparseCladesChallenge.simultaneous_second_moment_bound,
    `SparseCladesChallenge.sum_second_moment_identity,
    `SparseCladesChallenge.uncorrelated_sum_bound,
    `SparseCladesChallenge.uncorrelated_average_bound,
    `SparseCladesChallenge.simultaneous_budget_bound,
    `SparseCladesChallenge.mean_star,
    `SparseCladesChallenge.context_card,
    `SparseCladesChallenge.aggregate_bucket,
    `SparseCladesChallenge.aggregate_invariant,
    `SparseCladesChallenge.residual_lower,
    `SparseCladesChallenge.crossing_triple,
    `SparseCladesChallenge.star_separation,
    `SparseCladesChallenge.star_characterization,
    `SparseCladesChallenge.star_signal,
    `SparseCladesChallenge.tree_pair_gap,
    `SparseCladesChallenge.early_margin,
    `SparseCladesChallenge.branch_signal,
    `SparseCladesChallenge.uniform_consistency,
    `SparseCladesChallenge.uniform_bound,
    `SparseCladesChallenge.scan_greedy,
    `SparseCladesChallenge.anomaly_failure,
    `SparseCladesChallenge.protected_exact,
    `SparseCladesChallenge.side_stable,
    `SparseCladesChallenge.l1_coordinate,
    `SparseCladesChallenge.hybrid_recovery,
    `SparseCladesChallenge.joint_recovery,
    `SparseCladesChallenge.signal_eventually,
    `SparseCladesChallenge.untied_regular,
    `SparseCladesChallenge.regular_eventually,
    `SparseCladesChallenge.sample_nonneg,
    `SparseCladesChallenge.sample_unit,
    `SparseCladesChallenge.independent_product,
    `SparseCladesChallenge.centered_cross,
    `SparseCladesChallenge.total_frequency,
    `SparseCladesChallenge.frequency_variance,
    `SparseCladesChallenge.table_second_moment,
    `SparseCladesChallenge.rate_range,
    `SparseCladesChallenge.finite_hybrid,
    `SparseCladesChallenge.finite_comparison,
    `SparseCladesChallenge.independent_limit,
    `SparseCladesChallenge.star_consistency,
    `SparseCladesChallenge.comparison_limit,
    `SparseCladesChallenge.average_range,
    `SparseCladesChallenge.mixture_consistency,
    `SparseCladesChallenge.star_average,
    `SparseCladesChallenge.anomaly_floor,
    `SparseCladesChallenge.mixture_gain,
    `SparseCladesChallenge.mixture_improvement,
    `SparseCladesChallenge.integrated_limit,
    `SparseCladesChallenge.predictive_comparison,
    `SparseCladesChallenge.strict_improvement,
    `SparseCladesChallenge.majority_criterion,
    `SparseCladesChallenge.rational_schedule,
    `SparseCladesChallenge.quartet_gap,
    `SparseCladesChallenge.only_conflict,
    `SparseCladesChallenge.embedded_anomaly,
    `SparseCladesChallenge.zone_lower_bound,
    `SparseCladesChallenge.average_bound,
    `SparseCladesChallenge.finite_improvement]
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

#verify_hybrid
