module
public meta import Lean.Elab.Command
import all MedianBarrier
import all MedianBarrier.Alignment
import all MedianBarrier.Candidates
import all MedianBarrier.Defs
import all MedianBarrier.FiniteBound
import all MedianBarrier.Main
import all MedianBarrier.Metric
import all MedianBarrier.Optima
import all MedianBarrier.Ratio
import all MedianBarrier.SharpDefs
import all MedianBarrier.SharpMetric
import all MedianBarrier.Sharpness
import all MedianBarrier.Solution
import all MedianBarrier.Stability
import all MedianBarrier.Transfer
import all MedianBarrier.UpperBound
import all MedianBarrier.WordDefs
import all MedianBarrier.Words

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
  [("lem:word", ``MedianBarrier.word_attained),
   ("lem:word", ``MedianBarrier.word_lower),
   ("lem:word", ``MedianBarrier.word_reversal),
   ("lem:word", ``MedianBarrier.word_zero),
   ("lem:word", ``MedianBarrier.word_self),
   ("lem:word", ``MedianBarrier.word_splice),
   ("lem:word", ``MedianBarrier.words_metric),
   ("lem:column", ``MedianBarrier.delete_columns_words),
   ("lem:column", ``MedianBarrier.delete_columns_cost),
   ("lem:column", ``MedianBarrier.cost_right_empty),
   ("lem:column", ``MedianBarrier.edit_delete_all),
   ("lem:column", ``MedianBarrier.edit_le_alignment),
   ("lem:column", ``MedianBarrier.edit_attained),
   ("lem:column", ``MedianBarrier.edit_to_is_column_minimum),
   ("lem:column", ``MedianBarrier.edit_length_bound),
   ("lem:column", ``MedianBarrier.nonsingleton_edit_lower),
   ("lem:column", ``MedianBarrier.edit_singleton),
   ("lem:metric", ``MedianBarrier.distance_self),
   ("lem:metric", ``MedianBarrier.distance_symmetric),
   ("lem:metric", ``MedianBarrier.distance_upper),
   ("lem:metric", ``MedianBarrier.distance_positive),
   ("lem:metric", ``MedianBarrier.distance_triangle),
   ("lem:metric", ``MedianBarrier.scoring_is_metric),
   ("lem:metric", ``MedianBarrier.scoring_range),
   ("lem:metric", ``MedianBarrier.distance_to_leaf_hub),
   ("lem:metric", ``MedianBarrier.distance_to_leaf_leaf),
   ("lem:metric", ``MedianBarrier.distance_to_leaf_decoy),
   ("lem:metric", ``MedianBarrier.decoy_leaf_lower),
   ("lem:candidates", ``MedianBarrier.word_singleton),
   ("lem:candidates", ``MedianBarrier.subset_hub_cost),
   ("lem:candidates", ``MedianBarrier.subset_decoy_supported),
   ("lem:candidates", ``MedianBarrier.sum_zero_at),
   ("lem:candidates", ``MedianBarrier.subset_leaf_cost),
   ("lem:candidates", ``MedianBarrier.subset_nonsingleton_lower),
   ("lem:candidates", ``MedianBarrier.every_subset_median_is_singleton),
   ("lem:candidates", ``MedianBarrier.extend_to_block),
   ("lem:candidates", ``MedianBarrier.hub_is_no_small_subset_median),
   ("lem:candidates", ``MedianBarrier.leaf_is_candidate),
   ("lem:candidates", ``MedianBarrier.decoy_is_median),
   ("lem:candidates", ``MedianBarrier.decoy_is_candidate),
   ("lem:candidates", ``MedianBarrier.candidate_characterization),
   ("thm:original", ``MedianBarrier.sum_membership),
   ("thm:original", ``MedianBarrier.star_hub_cost),
   ("thm:original", ``MedianBarrier.star_leaf_cost),
   ("thm:original", ``MedianBarrier.star_decoy_cost),
   ("thm:original", ``MedianBarrier.leaf_cost_int),
   ("thm:original", ``MedianBarrier.decoy_cost_int),
   ("thm:original", ``MedianBarrier.strict_point_gaps),
   ("thm:original", ``MedianBarrier.hub_is_unique_global_optimum),
   ("thm:original", ``MedianBarrier.candidate_cost_lower),
   ("thm:original", ``MedianBarrier.candidate_cost_attained),
   ("thm:original", ``MedianBarrier.exact_pool_optimum),
   ("thm:triple", ``MedianBarrier.triple_pool_value),
   ("thm:triple", ``MedianBarrier.witness_parameters),
   ("thm:triple", ``MedianBarrier.witness_cost_gap),
   ("thm:triple", ``MedianBarrier.no_factor_below_two),
   ("thm:triple", ``MedianBarrier.triple_star_obstruction),
   ("lem:leaf", ``MedianBarrier.double_incidence),
   ("lem:leaf", ``MedianBarrier.star_medoid_upper),
   ("thm:upper", ``MedianBarrier.light_subset),
   ("thm:upper", ``MedianBarrier.subset_triangle),
   ("thm:upper", ``MedianBarrier.subset_bound),
   ("thm:upper", ``MedianBarrier.representative_bound),
   ("thm:upper", ``MedianBarrier.pair_at_equality),
   ("thm:upper", ``MedianBarrier.all_ties_strict),
   ("lem:sharp", ``MedianBarrier.sharp_self),
   ("lem:sharp", ``MedianBarrier.sharp_symmetric),
   ("lem:sharp", ``MedianBarrier.sharp_upper),
   ("lem:sharp", ``MedianBarrier.sharp_positive),
   ("lem:sharp", ``MedianBarrier.sharp_triangle),
   ("lem:sharp", ``MedianBarrier.sharp_is_metric),
   ("lem:sharp", ``MedianBarrier.sharp_range),
   ("thm:closed", ``MedianBarrier.sharp_singleton),
   ("thm:closed", ``MedianBarrier.support_dominates),
   ("thm:closed", ``MedianBarrier.sharp_pool_forward),
   ("thm:closed", ``MedianBarrier.sharp_pair_lower),
   ("thm:closed", ``MedianBarrier.sharp_pool_exact),
   ("thm:closed", ``MedianBarrier.common_competitor),
   ("thm:closed", ``MedianBarrier.median_stability),
   ("thm:closed", ``MedianBarrier.iterated_pool_exact),
   ("thm:witness", ``MedianBarrier.sharp_hub),
   ("thm:witness", ``MedianBarrier.sharp_leaf),
   ("thm:witness", ``MedianBarrier.sharp_decoy),
   ("thm:witness", ``MedianBarrier.sharp_pool_value),
   ("thm:witness", ``MedianBarrier.sharp_optimum),
   ("thm:witness", ``MedianBarrier.finite_witness),
   ("thm:edit", ``MedianBarrier.word_median_exists),
   ("thm:edit", ``MedianBarrier.strict_word_bound),
   ("thm:edit", ``MedianBarrier.sharp_score),
   ("thm:edit", ``MedianBarrier.sharp_word),
   ("thm:edit", ``MedianBarrier.sharp_objective),
   ("thm:edit", ``MedianBarrier.sharp_seed),
   ("thm:edit", ``MedianBarrier.hull_exact),
   ("thm:edit", ``MedianBarrier.sharp_word_witness)]

elab "#verify_medianbarrier" : command => do
  let env ← getEnv
  let included : List Name := [`MedianBarrier,
    `MedianBarrier.Alignment,
    `MedianBarrier.Candidates,
    `MedianBarrier.Defs,
    `MedianBarrier.FiniteBound,
    `MedianBarrier.Main,
    `MedianBarrier.Metric,
    `MedianBarrier.Optima,
    `MedianBarrier.Ratio,
    `MedianBarrier.SharpDefs,
    `MedianBarrier.SharpMetric,
    `MedianBarrier.Sharpness,
    `MedianBarrier.Solution,
    `MedianBarrier.Stability,
    `MedianBarrier.Transfer,
    `MedianBarrier.UpperBound,
    `MedianBarrier.WordDefs,
    `MedianBarrier.Words]
  let required : List Name := [`MedianBarrierChallenge.word_attained,
    `MedianBarrierChallenge.word_lower,
    `MedianBarrierChallenge.word_reversal,
    `MedianBarrierChallenge.word_zero,
    `MedianBarrierChallenge.word_self,
    `MedianBarrierChallenge.word_splice,
    `MedianBarrierChallenge.words_metric,
    `MedianBarrierChallenge.delete_columns_words,
    `MedianBarrierChallenge.delete_columns_cost,
    `MedianBarrierChallenge.cost_right_empty,
    `MedianBarrierChallenge.edit_delete_all,
    `MedianBarrierChallenge.edit_le_alignment,
    `MedianBarrierChallenge.edit_attained,
    `MedianBarrierChallenge.edit_to_is_column_minimum,
    `MedianBarrierChallenge.edit_length_bound,
    `MedianBarrierChallenge.nonsingleton_edit_lower,
    `MedianBarrierChallenge.edit_singleton,
    `MedianBarrierChallenge.distance_self,
    `MedianBarrierChallenge.distance_symmetric,
    `MedianBarrierChallenge.distance_upper,
    `MedianBarrierChallenge.distance_positive,
    `MedianBarrierChallenge.distance_triangle,
    `MedianBarrierChallenge.scoring_is_metric,
    `MedianBarrierChallenge.scoring_range,
    `MedianBarrierChallenge.distance_to_leaf_hub,
    `MedianBarrierChallenge.distance_to_leaf_leaf,
    `MedianBarrierChallenge.distance_to_leaf_decoy,
    `MedianBarrierChallenge.decoy_leaf_lower,
    `MedianBarrierChallenge.word_singleton,
    `MedianBarrierChallenge.subset_hub_cost,
    `MedianBarrierChallenge.subset_decoy_supported,
    `MedianBarrierChallenge.sum_zero_at,
    `MedianBarrierChallenge.subset_leaf_cost,
    `MedianBarrierChallenge.subset_nonsingleton_lower,
    `MedianBarrierChallenge.every_subset_median_is_singleton,
    `MedianBarrierChallenge.extend_to_block,
    `MedianBarrierChallenge.hub_is_no_small_subset_median,
    `MedianBarrierChallenge.leaf_is_candidate,
    `MedianBarrierChallenge.decoy_is_median,
    `MedianBarrierChallenge.decoy_is_candidate,
    `MedianBarrierChallenge.candidate_characterization,
    `MedianBarrierChallenge.sum_membership,
    `MedianBarrierChallenge.star_hub_cost,
    `MedianBarrierChallenge.star_leaf_cost,
    `MedianBarrierChallenge.star_decoy_cost,
    `MedianBarrierChallenge.leaf_cost_int,
    `MedianBarrierChallenge.decoy_cost_int,
    `MedianBarrierChallenge.strict_point_gaps,
    `MedianBarrierChallenge.hub_is_unique_global_optimum,
    `MedianBarrierChallenge.candidate_cost_lower,
    `MedianBarrierChallenge.candidate_cost_attained,
    `MedianBarrierChallenge.exact_pool_optimum,
    `MedianBarrierChallenge.triple_pool_value,
    `MedianBarrierChallenge.witness_parameters,
    `MedianBarrierChallenge.witness_cost_gap,
    `MedianBarrierChallenge.no_factor_below_two,
    `MedianBarrierChallenge.triple_star_obstruction,
    `MedianBarrierChallenge.double_incidence,
    `MedianBarrierChallenge.star_medoid_upper,
    `MedianBarrierChallenge.light_subset,
    `MedianBarrierChallenge.subset_triangle,
    `MedianBarrierChallenge.subset_bound,
    `MedianBarrierChallenge.representative_bound,
    `MedianBarrierChallenge.pair_at_equality,
    `MedianBarrierChallenge.all_ties_strict,
    `MedianBarrierChallenge.sharp_self,
    `MedianBarrierChallenge.sharp_symmetric,
    `MedianBarrierChallenge.sharp_upper,
    `MedianBarrierChallenge.sharp_positive,
    `MedianBarrierChallenge.sharp_triangle,
    `MedianBarrierChallenge.sharp_is_metric,
    `MedianBarrierChallenge.sharp_range,
    `MedianBarrierChallenge.sharp_singleton,
    `MedianBarrierChallenge.support_dominates,
    `MedianBarrierChallenge.sharp_pool_forward,
    `MedianBarrierChallenge.sharp_pair_lower,
    `MedianBarrierChallenge.sharp_pool_exact,
    `MedianBarrierChallenge.common_competitor,
    `MedianBarrierChallenge.median_stability,
    `MedianBarrierChallenge.iterated_pool_exact,
    `MedianBarrierChallenge.sharp_hub,
    `MedianBarrierChallenge.sharp_leaf,
    `MedianBarrierChallenge.sharp_decoy,
    `MedianBarrierChallenge.sharp_pool_value,
    `MedianBarrierChallenge.sharp_optimum,
    `MedianBarrierChallenge.finite_witness,
    `MedianBarrierChallenge.word_median_exists,
    `MedianBarrierChallenge.strict_word_bound,
    `MedianBarrierChallenge.sharp_score,
    `MedianBarrierChallenge.sharp_word,
    `MedianBarrierChallenge.sharp_objective,
    `MedianBarrierChallenge.sharp_seed,
    `MedianBarrierChallenge.hull_exact,
    `MedianBarrierChallenge.sharp_word_witness]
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

#verify_medianbarrier
