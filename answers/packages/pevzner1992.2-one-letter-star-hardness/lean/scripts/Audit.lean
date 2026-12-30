module
public meta import Lean.Elab.Command
import all StarGuide
import all StarGuide.Alignment
import all StarGuide.Approximation
import all StarGuide.Binary
import all StarGuide.Bits
import all StarGuide.Boundary
import all StarGuide.Counting
import all StarGuide.Defs
import all StarGuide.Encoding
import all StarGuide.ExactCover
import all StarGuide.Factor
import all StarGuide.Main
import all StarGuide.Metric
import all StarGuide.Padding
import all StarGuide.Panels
import all StarGuide.Reduction
import all StarGuide.Solution
import all StarGuide.Structures
import all StarGuide.Weight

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
  [("lem:guide", ``StarGuide.weight_outside),
   ("lem:guide", ``StarGuide.sum_offdiag_const),
   ("lem:guide", ``StarGuide.total_offdiag_const),
   ("lem:guide", ``StarGuide.endpoint_incidence),
   ("lem:guide", ``StarGuide.guide_distinct),
   ("lem:guide", ``StarGuide.leaf_distinct),
   ("lem:guide", ``StarGuide.hub_indicator_total),
   ("lem:guide", ``StarGuide.hub_leaf_count),
   ("lem:guide", ``StarGuide.fixed_hub_some),
   ("lem:guide", ``StarGuide.fixed_hub_optionCongr),
   ("lem:guide", ``StarGuide.parameter_bounds),
   ("lem:guide", ``StarGuide.positive_weight),
   ("lem:score", ``StarGuide.guideScore_mono),
   ("lem:score", ``StarGuide.within_nonneg),
   ("lem:score", ``StarGuide.within_mono),
   ("lem:score", ``StarGuide.strict_spoke),
   ("lem:score", ``StarGuide.missing_nonneg),
   ("lem:score", ``StarGuide.missing_le_one),
   ("lem:score", ``StarGuide.bad_count_bounds),
   ("lem:score", ``StarGuide.bad_term_le),
   ("lem:score", ``StarGuide.zero_bad_iff_clique_partition),
   ("lem:pad", ``StarGuide.mem_selected),
   ("lem:pad", ``StarGuide.mem_fiber),
   ("lem:pad", ``StarGuide.count_eq),
   ("lem:pad", ``StarGuide.count_and),
   ("lem:pad", ``StarGuide.mark_eq),
   ("lem:pad", ``StarGuide.mark_false),
   ("lem:pad", ``StarGuide.pad_iff),
   ("lem:pad", ``StarGuide.pad_uniform),
   ("lem:pad", ``StarGuide.regular_size),
   ("lem:incidence", ``StarGuide.prefix_count),
   ("lem:incidence", ``StarGuide.extended_left),
   ("lem:incidence", ``StarGuide.extended_right),
   ("lem:incidence", ``StarGuide.extended_private),
   ("lem:incidence", ``StarGuide.represent_exists),
   ("lem:incidence", ``StarGuide.left_count),
   ("lem:incidence", ``StarGuide.right_count),
   ("lem:incidence", ``StarGuide.extended_balanced),
   ("lem:incidence", ``StarGuide.extended_cover_iff),
   ("lem:decompose", ``StarGuide.partition_factor),
   ("lem:decompose", ``StarGuide.owner_count),
   ("lem:decompose", ``StarGuide.factor_touch),
   ("lem:decompose", ``StarGuide.star_block),
   ("lem:residual", ``StarGuide.left_reservation),
   ("lem:residual", ``StarGuide.residual_iff),
   ("lem:residual", ``StarGuide.right_of_factor),
   ("thm:factor", ``StarGuide.row_count),
   ("thm:factor", ``StarGuide.row_unique),
   ("thm:factor", ``StarGuide.line_factor_iff),
   ("thm:factor", ``StarGuide.many_misses),
   ("thm:factor", ``StarGuide.line_sparse),
   ("lem:size", ``StarGuide.total_edges),
   ("lem:size", ``StarGuide.bit_width),
   ("lem:size", ``StarGuide.many_blocks),
   ("lem:size", ``StarGuide.instance_exists),
   ("lem:size", ``StarGuide.root_exists),
   ("lem:bits", ``StarGuide.occupied_size),
   ("lem:bits", ``StarGuide.hits_size),
   ("lem:bits", ``StarGuide.hits_occupied),
   ("lem:bits", ``StarGuide.bit_one),
   ("lem:bits", ``StarGuide.bit_gap),
   ("lem:bits", ``StarGuide.unit_eq_sum),
   ("lem:bits", ``StarGuide.diff_lower),
   ("lem:bits", ``StarGuide.gap_lower),
   ("lem:bits", ``StarGuide.hit_lower),
   ("lem:bits", ``StarGuide.before_count),
   ("lem:bits", ``StarGuide.shift_count),
   ("lem:bits", ``StarGuide.equal_columns),
   ("lem:spacing", ``StarGuide.small_shift),
   ("lem:spacing", ``StarGuide.hit_inter),
   ("lem:spacing", ``StarGuide.ham_formula),
   ("lem:spacing", ``StarGuide.ham_symm),
   ("lem:spacing", ``StarGuide.aligned_lower),
   ("lem:spacing", ``StarGuide.ungapped_eq),
   ("lem:spacing", ``StarGuide.packed_eq),
   ("lem:spacing", ``StarGuide.bit_lower),
   ("lem:spacing", ``StarGuide.unshifted_score),
   ("lem:spacing", ``StarGuide.ordinary_min),
   ("lem:zero", ``StarGuide.zero_stem),
   ("lem:zero", ``StarGuide.ordinary_rigidity),
   ("lem:zero", ``StarGuide.best_zero_ungapped),
   ("thm:light", ``StarGuide.light_apart),
   ("thm:light", ``StarGuide.light_distance),
   ("thm:light", ``StarGuide.light_identity),
   ("thm:light", ``StarGuide.light_optimal),
   ("lem:words", ``StarGuide.place_inj),
   ("lem:words", ``StarGuide.cross_ne),
   ("lem:words", ``StarGuide.weight_two),
   ("lem:words", ``StarGuide.encode_even),
   ("lem:words", ``StarGuide.encode_apart),
   ("lem:words", ``StarGuide.pair_inter),
   ("lem:words", ``StarGuide.encode_common),
   ("lem:words", ``StarGuide.ham_encode),
   ("lem:words", ``StarGuide.encode_distinct),
   ("lem:words", ``StarGuide.coordinate_bound),
   ("lem:hub", ``StarGuide.binary_within),
   ("lem:hub", ``StarGuide.binary_spokes),
   ("lem:hub", ``StarGuide.binary_hub),
   ("lem:hub", ``StarGuide.count_misses),
   ("lem:hub", ``StarGuide.binary_gap),
   ("lem:hub", ``StarGuide.binary_center),
   ("thm:binary", ``StarGuide.normalize_binary),
   ("thm:binary", ``StarGuide.binary_threshold),
   ("thm:binary", ``StarGuide.best_binary_iff),
   ("thm:binary", ``StarGuide.binary_exists),
   ("thm:binary", ``StarGuide.binary_factor),
   ("thm:binary", ``StarGuide.exact_binary),
   ("lem:anchored", ``StarGuide.anchored_weight),
   ("lem:anchored", ``StarGuide.anchored_apart),
   ("lem:anchored", ``StarGuide.anchored_coordinate),
   ("lem:anchored", ``StarGuide.root_distance),
   ("lem:anchored", ``StarGuide.leaf_distance),
   ("lem:anchored", ``StarGuide.root_bounds),
   ("lem:anchored", ``StarGuide.anchored_bounds),
   ("lem:anchored", ``StarGuide.anchored_distinct),
   ("lem:spokes", ``StarGuide.root_spokes),
   ("lem:spokes", ``StarGuide.other_spokes),
   ("lem:spokes", ``StarGuide.root_score),
   ("lem:swap", ``StarGuide.swap_center),
   ("lem:swap", ``StarGuide.swap_leaf),
   ("lem:swap", ``StarGuide.swap_within),
   ("lem:swap", ``StarGuide.swap_improves),
   ("lem:swap", ``StarGuide.root_normalize),
   ("lem:swap", ``StarGuide.best_root),
   ("thm:hard", ``StarGuide.root_threshold),
   ("thm:hard", ``StarGuide.exact_anchored),
   ("thm:hard", ``StarGuide.optimal_guide_iff),
   ("lem:metric", ``StarGuide.missing_symm),
   ("lem:metric", ``StarGuide.letter_self),
   ("lem:metric", ``StarGuide.letter_symm),
   ("lem:metric", ``StarGuide.letter_bounds),
   ("lem:metric", ``StarGuide.letter_le_twice),
   ("lem:metric", ``StarGuide.symbol_self),
   ("lem:metric", ``StarGuide.symbol_symm),
   ("lem:metric", ``StarGuide.symbol_bounds),
   ("lem:metric", ``StarGuide.scoring_is_metric),
   ("lem:metric", ``StarGuide.near_uniform),
   ("lem:metric", ``StarGuide.letter_hub),
   ("lem:metric", ``StarGuide.letter_real),
   ("lem:metric", ``StarGuide.hub_indicator_nonneg),
   ("lem:metric", ``StarGuide.letter_with_hub_correction),
   ("lem:column", ``StarGuide.words_have_length_one),
   ("lem:column", ``StarGuide.pairScore_is_column_sum),
   ("lem:column", ``StarGuide.pairScore_lower),
   ("lem:column", ``StarGuide.canonical_is_minimum),
   ("lem:column", ``StarGuide.one_column_attains),
   ("lem:gap", ``StarGuide.hub_score_identity),
   ("lem:gap", ``StarGuide.nonhub_spoke_lower),
   ("lem:gap", ``StarGuide.nonhub_within_lower),
   ("lem:gap", ``StarGuide.nonhub_score_gap),
   ("lem:gap", ``StarGuide.every_hub_beats_nonhub),
   ("lem:gap", ``StarGuide.normalize_guide),
   ("thm:single", ``StarGuide.exact_threshold),
   ("thm:single", ``StarGuide.factor_threshold),
   ("thm:single", ``StarGuide.optimal_center),
   ("thm:single", ``StarGuide.optimal_hub_iff),
   ("thm:single", ``StarGuide.optimizer_exists),
   ("lem:glue", ``StarGuide.raw_cons),
   ("lem:glue", ``StarGuide.cost_cons),
   ("lem:glue", ``StarGuide.agrees_cons),
   ("lem:glue", ``StarGuide.agrees_gap),
   ("lem:glue", ``StarGuide.piece_left),
   ("lem:glue", ``StarGuide.piece_right),
   ("lem:glue", ``StarGuide.glue_pair),
   ("lem:glue", ``StarGuide.agrees_trans),
   ("lem:glue", ``StarGuide.glue_family),
   ("thm:approx", ``StarGuide.panel_properties),
   ("thm:approx", ``StarGuide.within_bound),
   ("thm:approx", ``StarGuide.guide_sandwich),
   ("thm:approx", ``StarGuide.spoke_total),
   ("thm:approx", ``StarGuide.guide_ratio),
   ("thm:approx", ``StarGuide.median_bound)]

elab "#verify_starguide" : command => do
  let env ← getEnv
  let included : List Name := [`StarGuide,
    `StarGuide.Alignment,
    `StarGuide.Approximation,
    `StarGuide.Binary,
    `StarGuide.Bits,
    `StarGuide.Boundary,
    `StarGuide.Counting,
    `StarGuide.Defs,
    `StarGuide.Encoding,
    `StarGuide.ExactCover,
    `StarGuide.Factor,
    `StarGuide.Main,
    `StarGuide.Metric,
    `StarGuide.Padding,
    `StarGuide.Panels,
    `StarGuide.Reduction,
    `StarGuide.Solution,
    `StarGuide.Structures,
    `StarGuide.Weight]
  let required : List Name := [`StarGuideChallenge.weight_outside,
    `StarGuideChallenge.sum_offdiag_const,
    `StarGuideChallenge.total_offdiag_const,
    `StarGuideChallenge.endpoint_incidence,
    `StarGuideChallenge.guide_distinct,
    `StarGuideChallenge.leaf_distinct,
    `StarGuideChallenge.hub_indicator_total,
    `StarGuideChallenge.hub_leaf_count,
    `StarGuideChallenge.fixed_hub_some,
    `StarGuideChallenge.fixed_hub_optionCongr,
    `StarGuideChallenge.parameter_bounds,
    `StarGuideChallenge.positive_weight,
    `StarGuideChallenge.guideScore_mono,
    `StarGuideChallenge.within_nonneg,
    `StarGuideChallenge.within_mono,
    `StarGuideChallenge.strict_spoke,
    `StarGuideChallenge.missing_nonneg,
    `StarGuideChallenge.missing_le_one,
    `StarGuideChallenge.bad_count_bounds,
    `StarGuideChallenge.bad_term_le,
    `StarGuideChallenge.zero_bad_iff_clique_partition,
    `StarGuideChallenge.mem_selected,
    `StarGuideChallenge.mem_fiber,
    `StarGuideChallenge.count_eq,
    `StarGuideChallenge.count_and,
    `StarGuideChallenge.mark_eq,
    `StarGuideChallenge.mark_false,
    `StarGuideChallenge.pad_iff,
    `StarGuideChallenge.pad_uniform,
    `StarGuideChallenge.regular_size,
    `StarGuideChallenge.prefix_count,
    `StarGuideChallenge.extended_left,
    `StarGuideChallenge.extended_right,
    `StarGuideChallenge.extended_private,
    `StarGuideChallenge.represent_exists,
    `StarGuideChallenge.left_count,
    `StarGuideChallenge.right_count,
    `StarGuideChallenge.extended_balanced,
    `StarGuideChallenge.extended_cover_iff,
    `StarGuideChallenge.partition_factor,
    `StarGuideChallenge.owner_count,
    `StarGuideChallenge.factor_touch,
    `StarGuideChallenge.star_block,
    `StarGuideChallenge.left_reservation,
    `StarGuideChallenge.residual_iff,
    `StarGuideChallenge.right_of_factor,
    `StarGuideChallenge.row_count,
    `StarGuideChallenge.row_unique,
    `StarGuideChallenge.line_factor_iff,
    `StarGuideChallenge.many_misses,
    `StarGuideChallenge.line_sparse,
    `StarGuideChallenge.total_edges,
    `StarGuideChallenge.bit_width,
    `StarGuideChallenge.many_blocks,
    `StarGuideChallenge.instance_exists,
    `StarGuideChallenge.root_exists,
    `StarGuideChallenge.occupied_size,
    `StarGuideChallenge.hits_size,
    `StarGuideChallenge.hits_occupied,
    `StarGuideChallenge.bit_one,
    `StarGuideChallenge.bit_gap,
    `StarGuideChallenge.unit_eq_sum,
    `StarGuideChallenge.diff_lower,
    `StarGuideChallenge.gap_lower,
    `StarGuideChallenge.hit_lower,
    `StarGuideChallenge.before_count,
    `StarGuideChallenge.shift_count,
    `StarGuideChallenge.equal_columns,
    `StarGuideChallenge.small_shift,
    `StarGuideChallenge.hit_inter,
    `StarGuideChallenge.ham_formula,
    `StarGuideChallenge.ham_symm,
    `StarGuideChallenge.aligned_lower,
    `StarGuideChallenge.ungapped_eq,
    `StarGuideChallenge.packed_eq,
    `StarGuideChallenge.bit_lower,
    `StarGuideChallenge.unshifted_score,
    `StarGuideChallenge.ordinary_min,
    `StarGuideChallenge.zero_stem,
    `StarGuideChallenge.ordinary_rigidity,
    `StarGuideChallenge.best_zero_ungapped,
    `StarGuideChallenge.light_apart,
    `StarGuideChallenge.light_distance,
    `StarGuideChallenge.light_identity,
    `StarGuideChallenge.light_optimal,
    `StarGuideChallenge.place_inj,
    `StarGuideChallenge.cross_ne,
    `StarGuideChallenge.weight_two,
    `StarGuideChallenge.encode_even,
    `StarGuideChallenge.encode_apart,
    `StarGuideChallenge.pair_inter,
    `StarGuideChallenge.encode_common,
    `StarGuideChallenge.ham_encode,
    `StarGuideChallenge.encode_distinct,
    `StarGuideChallenge.coordinate_bound,
    `StarGuideChallenge.binary_within,
    `StarGuideChallenge.binary_spokes,
    `StarGuideChallenge.binary_hub,
    `StarGuideChallenge.count_misses,
    `StarGuideChallenge.binary_gap,
    `StarGuideChallenge.binary_center,
    `StarGuideChallenge.normalize_binary,
    `StarGuideChallenge.binary_threshold,
    `StarGuideChallenge.best_binary_iff,
    `StarGuideChallenge.binary_exists,
    `StarGuideChallenge.binary_factor,
    `StarGuideChallenge.exact_binary,
    `StarGuideChallenge.anchored_weight,
    `StarGuideChallenge.anchored_apart,
    `StarGuideChallenge.anchored_coordinate,
    `StarGuideChallenge.root_distance,
    `StarGuideChallenge.leaf_distance,
    `StarGuideChallenge.root_bounds,
    `StarGuideChallenge.anchored_bounds,
    `StarGuideChallenge.anchored_distinct,
    `StarGuideChallenge.root_spokes,
    `StarGuideChallenge.other_spokes,
    `StarGuideChallenge.root_score,
    `StarGuideChallenge.swap_center,
    `StarGuideChallenge.swap_leaf,
    `StarGuideChallenge.swap_within,
    `StarGuideChallenge.swap_improves,
    `StarGuideChallenge.root_normalize,
    `StarGuideChallenge.best_root,
    `StarGuideChallenge.root_threshold,
    `StarGuideChallenge.exact_anchored,
    `StarGuideChallenge.optimal_guide_iff,
    `StarGuideChallenge.missing_symm,
    `StarGuideChallenge.letter_self,
    `StarGuideChallenge.letter_symm,
    `StarGuideChallenge.letter_bounds,
    `StarGuideChallenge.letter_le_twice,
    `StarGuideChallenge.symbol_self,
    `StarGuideChallenge.symbol_symm,
    `StarGuideChallenge.symbol_bounds,
    `StarGuideChallenge.scoring_is_metric,
    `StarGuideChallenge.near_uniform,
    `StarGuideChallenge.letter_hub,
    `StarGuideChallenge.letter_real,
    `StarGuideChallenge.hub_indicator_nonneg,
    `StarGuideChallenge.letter_with_hub_correction,
    `StarGuideChallenge.words_have_length_one,
    `StarGuideChallenge.pairScore_is_column_sum,
    `StarGuideChallenge.pairScore_lower,
    `StarGuideChallenge.canonical_is_minimum,
    `StarGuideChallenge.one_column_attains,
    `StarGuideChallenge.hub_score_identity,
    `StarGuideChallenge.nonhub_spoke_lower,
    `StarGuideChallenge.nonhub_within_lower,
    `StarGuideChallenge.nonhub_score_gap,
    `StarGuideChallenge.every_hub_beats_nonhub,
    `StarGuideChallenge.normalize_guide,
    `StarGuideChallenge.exact_threshold,
    `StarGuideChallenge.factor_threshold,
    `StarGuideChallenge.optimal_center,
    `StarGuideChallenge.optimal_hub_iff,
    `StarGuideChallenge.optimizer_exists,
    `StarGuideChallenge.raw_cons,
    `StarGuideChallenge.cost_cons,
    `StarGuideChallenge.agrees_cons,
    `StarGuideChallenge.agrees_gap,
    `StarGuideChallenge.piece_left,
    `StarGuideChallenge.piece_right,
    `StarGuideChallenge.glue_pair,
    `StarGuideChallenge.agrees_trans,
    `StarGuideChallenge.glue_family,
    `StarGuideChallenge.panel_properties,
    `StarGuideChallenge.within_bound,
    `StarGuideChallenge.guide_sandwich,
    `StarGuideChallenge.spoke_total,
    `StarGuideChallenge.guide_ratio,
    `StarGuideChallenge.median_bound]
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

#verify_starguide
