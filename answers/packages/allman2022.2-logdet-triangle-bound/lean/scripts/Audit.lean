module
public meta import Lean.Elab.Command
import all LogDetBound
import all LogDetBound.Ages
import all LogDetBound.Aperture
import all LogDetBound.Balanced
import all LogDetBound.BasisDefs
import all LogDetBound.Clock
import all LogDetBound.ClockDefs
import all LogDetBound.Comparison
import all LogDetBound.Defs
import all LogDetBound.DistanceDefs
import all LogDetBound.Distances
import all LogDetBound.DrawDefs
import all LogDetBound.LogDefs
import all LogDetBound.Main
import all LogDetBound.Marginal
import all LogDetBound.MatrixBound
import all LogDetBound.MeanModes
import all LogDetBound.Mixture
import all LogDetBound.ModeDefs
import all LogDetBound.ModeOrder
import all LogDetBound.Moments
import all LogDetBound.Order
import all LogDetBound.Population
import all LogDetBound.PopulationDefs
import all LogDetBound.PopulationModes
import all LogDetBound.Projectors
import all LogDetBound.RangeDefs
import all LogDetBound.Ranges
import all LogDetBound.Rigidity
import all LogDetBound.Routes
import all LogDetBound.Site
import all LogDetBound.Solution
import all LogDetBound.Spectrum
import all LogDetBound.Triangle
import all LogDetBound.TriangleWitness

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
  [("lem:exp", ``LogDetBound.exp_series),
   ("lem:exp", ``LogDetBound.exp_null_vector),
   ("lem:exp", ``LogDetBound.powers_nonneg),
   ("lem:exp", ``LogDetBound.exp_entry_pos),
   ("lem:exp", ``LogDetBound.exp_shift),
   ("lem:clock", ``LogDetBound.positive_stationary),
   ("lem:clock", ``LogDetBound.transition_positive),
   ("lem:clock", ``LogDetBound.transition_zero),
   ("lem:clock", ``LogDetBound.transition_kernel),
   ("lem:clock", ``LogDetBound.transition_compose),
   ("lem:clock", ``LogDetBound.transition_unit),
   ("lem:site", ``LogDetBound.row_variance),
   ("lem:site", ``LogDetBound.kernel_contraction),
   ("lem:site", ``LogDetBound.diagonal_square),
   ("lem:site", ``LogDetBound.pair_bilinear),
   ("lem:site", ``LogDetBound.pair_square),
   ("lem:site", ``LogDetBound.pair_monotone),
   ("lem:site", ``LogDetBound.pair_marginal_bound),
   ("lem:site", ``LogDetBound.pair_strict),
   ("lem:site", ``LogDetBound.pair_symmetric),
   ("lem:site", ``LogDetBound.pair_positive),
   ("lem:site", ``LogDetBound.pair_row),
   ("lem:site", ``LogDetBound.pair_separation),
   ("lem:site", ``LogDetBound.pair_comparison),
   ("lem:route", ``LogDetBound.selection_bound),
   ("lem:route", ``LogDetBound.selection_positive),
   ("lem:route", ``LogDetBound.selection_constant),
   ("lem:route", ``LogDetBound.outgroup_time_pos),
   ("lem:route", ``LogDetBound.sister_time_pos),
   ("lem:route", ``LogDetBound.sister_expansion),
   ("lem:route", ``LogDetBound.cross_expansion),
   ("lem:route", ``LogDetBound.conditional_symmetry),
   ("lem:route", ``LogDetBound.sister_entry_pos),
   ("lem:route", ``LogDetBound.sister_ceiling),
   ("lem:route", ``LogDetBound.cross_strict),
   ("lem:route", ``LogDetBound.conditional_rows),
   ("lem:route", ``LogDetBound.cross_entry_pos),
   ("lem:floor", ``LogDetBound.sister_floor),
   ("lem:floor", ``LogDetBound.cross_formula),
   ("lem:floor", ``LogDetBound.quadratic_expand),
   ("lem:floor", ``LogDetBound.conditional_floor),
   ("lem:floor", ``LogDetBound.conditional_block_nonneg),
   ("lem:floor", ``LogDetBound.conditional_block_strict),
   ("lem:integrate", ``LogDetBound.symmetric_positive),
   ("lem:integrate", ``LogDetBound.average_strict),
   ("lem:integrate", ``LogDetBound.average_bilinear),
   ("lem:integrate", ``LogDetBound.average_marginal),
   ("lem:integrate", ``LogDetBound.positive_marginal),
   ("lem:integrate", ``LogDetBound.average_block),
   ("lem:integrate", ``LogDetBound.average_symmetry),
   ("lem:integrate", ``LogDetBound.average_trace),
   ("lem:integrate", ``LogDetBound.average_pair_positive),
   ("lem:integrate", ``LogDetBound.average_pair_order),
   ("lem:prob", ``LogDetBound.entry_integrable),
   ("lem:prob", ``LogDetBound.site_integrable),
   ("lem:prob", ``LogDetBound.network_rows),
   ("lem:prob", ``LogDetBound.network_total),
   ("lem:network", ``LogDetBound.network_ceiling),
   ("lem:network", ``LogDetBound.network_cross_strict),
   ("lem:network", ``LogDetBound.network_entry_pos),
   ("lem:network", ``LogDetBound.network_block_nonneg),
   ("lem:network", ``LogDetBound.network_block_strict),
   ("lem:network", ``LogDetBound.network_positive),
   ("lem:network", ``LogDetBound.network_separation),
   ("lem:unit", ``LogDetBound.unit_rigidity),
   ("lem:unit", ``LogDetBound.one_le_det_of_sub_one_posSemidef),
   ("lem:schur", ``LogDetBound.schur_rigidity),
   ("lem:schur", ``LogDetBound.block_schur),
   ("lem:schur", ``LogDetBound.block_equality),
   ("lem:schur", ``LogDetBound.strict_block_bound),
   ("lem:schur", ``LogDetBound.strict_ceiling),
   ("thm:strict", ``LogDetBound.distance_interval),
   ("thm:strict", ``LogDetBound.normalize_interval),
   ("thm:strict", ``LogDetBound.network_determinants),
   ("thm:strict", ``LogDetBound.network_distances),
   ("thm:strict", ``LogDetBound.normalized_triangle_strict),
   ("lem:merger", ``LogDetBound.attempt_range),
   ("lem:merger", ``LogDetBound.attempt_min),
   ("lem:merger", ``LogDetBound.path_draw),
   ("lem:merger", ``LogDetBound.path_law),
   ("thm:triangle", ``LogDetBound.population_law),
   ("thm:triangle", ``LogDetBound.population_marginal),
   ("thm:triangle", ``LogDetBound.population_triangle),
   ("thm:triangle", ``LogDetBound.triangle_range),
   ("lem:order", ``LogDetBound.factor_positive),
   ("lem:order", ``LogDetBound.whiten),
   ("lem:order", ``LogDetBound.determinant_order),
   ("lem:order", ``LogDetBound.inverse_order),
   ("lem:order", ``LogDetBound.shift_identity),
   ("lem:order", ``LogDetBound.add_ratio),
   ("lem:order", ``LogDetBound.determinant_blend),
   ("lem:chord", ``LogDetBound.chord_product),
   ("lem:chord", ``LogDetBound.eigen_shift),
   ("lem:chord", ``LogDetBound.determinant_chord),
   ("lem:blend", ``LogDetBound.rises_trans),
   ("lem:blend", ``LogDetBound.rises_positive),
   ("lem:blend", ``LogDetBound.rises_det),
   ("lem:blend", ``LogDetBound.blend_rises),
   ("lem:blend", ``LogDetBound.blend_between),
   ("lem:blend", ``LogDetBound.ratio_interval),
   ("lem:blend", ``LogDetBound.ratio_order),
   ("lem:blend", ``LogDetBound.coordinate_ratio),
   ("thm:four", ``LogDetBound.tree_range),
   ("thm:four", ``LogDetBound.blend_chord),
   ("thm:four", ``LogDetBound.balanced_range),
   ("thm:four", ``LogDetBound.skew_product),
   ("thm:four", ``LogDetBound.skew_range),
   ("lem:proj", ``LogDetBound.mean_norm),
   ("lem:proj", ``LogDetBound.contrast_norm),
   ("lem:proj", ``LogDetBound.contrast_zero),
   ("lem:proj", ``LogDetBound.projector_rank),
   ("lem:proj", ``LogDetBound.mean_projector),
   ("lem:proj", ``LogDetBound.fast_projector),
   ("lem:proj", ``LogDetBound.orthogonal_pair),
   ("lem:proj", ``LogDetBound.kernel_det),
   ("lem:proj", ``LogDetBound.kernel_sum),
   ("lem:proj", ``LogDetBound.generator_action),
   ("lem:proj", ``LogDetBound.generator_trace),
   ("lem:proj", ``LogDetBound.generator_row),
   ("lem:proj", ``LogDetBound.generator_symmetry),
   ("lem:proj", ``LogDetBound.generator_positive),
   ("lem:proj", ``LogDetBound.rate_witness),
   ("lem:modes", ``LogDetBound.exp_eigenmatrix),
   ("lem:modes", ``LogDetBound.exp_generator),
   ("lem:modes", ``LogDetBound.pair_modes),
   ("lem:modes", ``LogDetBound.ratio_modes),
   ("lem:modes", ``LogDetBound.kernel_mean),
   ("lem:modes", ``LogDetBound.decay_integrable),
   ("lem:modes", ``LogDetBound.population_ratio),
   ("lem:laplace", ``LogDetBound.mode_integral),
   ("lem:laplace", ``LogDetBound.stretch_integral),
   ("lem:age", ``LogDetBound.mode_inverse),
   ("lem:age", ``LogDetBound.age_order),
   ("lem:age", ``LogDetBound.age_positive),
   ("lem:age", ``LogDetBound.mode_root),
   ("lem:age", ``LogDetBound.age_average),
   ("lem:age", ``LogDetBound.mode_bounds),
   ("lem:age", ``LogDetBound.mode_order),
   ("lem:age", ``LogDetBound.between_bounds),
   ("thm:linear", ``LogDetBound.tree_markers),
   ("thm:linear", ``LogDetBound.tree_witness),
   ("thm:linear", ``LogDetBound.skew_markers),
   ("thm:linear", ``LogDetBound.skew_witness),
   ("thm:linear", ``LogDetBound.tree_inside),
   ("thm:linear", ``LogDetBound.skew_inside),
   ("lem:early", ``LogDetBound.stretch_bounds),
   ("lem:early", ``LogDetBound.hybrid_bounds),
   ("lem:early", ``LogDetBound.triangle_inside),
   ("thm:early", ``LogDetBound.stretch_limit),
   ("thm:early", ``LogDetBound.early_limit),
   ("thm:early", ``LogDetBound.early_rate),
   ("thm:early", ``LogDetBound.triangle_markers),
   ("thm:early", ``LogDetBound.triangle_witness),
   ("thm:balanced", ``LogDetBound.top_ratio),
   ("thm:balanced", ``LogDetBound.balanced_peak),
   ("thm:balanced", ``LogDetBound.top_continuous),
   ("thm:balanced", ``LogDetBound.balanced_continuous),
   ("thm:balanced", ``LogDetBound.balanced_parameters),
   ("thm:balanced", ``LogDetBound.balanced_arm),
   ("thm:balanced", ``LogDetBound.balanced_witness),
   ("thm:balanced", ``LogDetBound.product_chord),
   ("thm:balanced", ``LogDetBound.balanced_bracket),
   ("thm:balanced", ``LogDetBound.balanced_inside),
   ("thm:raw", ``LogDetBound.raw_ranges),
   ("thm:raw", ``LogDetBound.coordinate_order),
   ("thm:raw", ``LogDetBound.coordinate_equal),
   ("thm:raw", ``LogDetBound.coordinate_one),
   ("thm:raw", ``LogDetBound.coordinate_sum),
   ("thm:raw", ``LogDetBound.distances_iff),
   ("cor:simplex", ``LogDetBound.cone_scale),
   ("cor:simplex", ``LogDetBound.coordinate_half),
   ("cor:simplex", ``LogDetBound.normalized_iff),
   ("cor:simplex", ``LogDetBound.triangle_simplex),
   ("lem:moment", ``LogDetBound.expect_nonneg),
   ("lem:moment", ``LogDetBound.expect_sum),
   ("lem:moment", ``LogDetBound.expect_square_sum),
   ("lem:moment", ``LogDetBound.expect_square_add),
   ("lem:moment", ``LogDetBound.sum_same_or_other),
   ("lem:moment", ``LogDetBound.score_second_moment),
   ("lem:moment", ``LogDetBound.nonneg_of_nat_quadratics),
   ("lem:moment", ``LogDetBound.replicated_block_nonnegative),
   ("thm:replication", ``LogDetBound.bilinear_single),
   ("thm:replication", ``LogDetBound.replicated_symmetric),
   ("thm:replication", ``LogDetBound.replicated_block_posSemidef),
   ("thm:replication", ``LogDetBound.replicated_schur_posSemidef),
   ("thm:replication", ``LogDetBound.replicated_principal_minor_nonnegative),
   ("thm:replication", ``LogDetBound.replicated_determinant_bound),
   ("thm:replication", ``LogDetBound.replicated_det_pos),
   ("thm:replication", ``LogDetBound.replicated_logDet_bound),
   ("thm:replication", ``LogDetBound.normalized_sister_le_half),
   ("thm:replication", ``LogDetBound.beyond_half_not_replicable)]

elab "#verify_logdetbound" : command => do
  let env ← getEnv
  let included : List Name := [`LogDetBound, `LogDetBound.Ages, `LogDetBound.Aperture, `LogDetBound.Balanced, `LogDetBound.BasisDefs, `LogDetBound.Clock, `LogDetBound.ClockDefs, `LogDetBound.Comparison, `LogDetBound.Defs, `LogDetBound.DistanceDefs, `LogDetBound.Distances, `LogDetBound.DrawDefs, `LogDetBound.LogDefs, `LogDetBound.Main, `LogDetBound.Marginal, `LogDetBound.MatrixBound, `LogDetBound.MeanModes, `LogDetBound.Mixture, `LogDetBound.ModeDefs, `LogDetBound.ModeOrder, `LogDetBound.Moments, `LogDetBound.Order, `LogDetBound.Population, `LogDetBound.PopulationDefs, `LogDetBound.PopulationModes, `LogDetBound.Projectors, `LogDetBound.RangeDefs, `LogDetBound.Ranges, `LogDetBound.Rigidity, `LogDetBound.Routes, `LogDetBound.Site, `LogDetBound.Solution, `LogDetBound.Spectrum, `LogDetBound.Triangle, `LogDetBound.TriangleWitness]
  let required : List Name := [`LogDetBoundChallenge.exp_series, `LogDetBoundChallenge.exp_null_vector, `LogDetBoundChallenge.powers_nonneg, `LogDetBoundChallenge.exp_entry_pos, `LogDetBoundChallenge.exp_shift, `LogDetBoundChallenge.positive_stationary, `LogDetBoundChallenge.transition_positive, `LogDetBoundChallenge.transition_zero, `LogDetBoundChallenge.transition_kernel, `LogDetBoundChallenge.transition_compose, `LogDetBoundChallenge.transition_unit, `LogDetBoundChallenge.row_variance, `LogDetBoundChallenge.kernel_contraction, `LogDetBoundChallenge.diagonal_square, `LogDetBoundChallenge.pair_bilinear, `LogDetBoundChallenge.pair_square, `LogDetBoundChallenge.pair_monotone, `LogDetBoundChallenge.pair_marginal_bound, `LogDetBoundChallenge.pair_strict, `LogDetBoundChallenge.pair_symmetric, `LogDetBoundChallenge.pair_positive, `LogDetBoundChallenge.pair_row, `LogDetBoundChallenge.pair_separation, `LogDetBoundChallenge.pair_comparison, `LogDetBoundChallenge.selection_bound, `LogDetBoundChallenge.selection_positive, `LogDetBoundChallenge.selection_constant, `LogDetBoundChallenge.outgroup_time_pos, `LogDetBoundChallenge.sister_time_pos, `LogDetBoundChallenge.sister_expansion, `LogDetBoundChallenge.cross_expansion, `LogDetBoundChallenge.conditional_symmetry, `LogDetBoundChallenge.sister_entry_pos, `LogDetBoundChallenge.sister_ceiling, `LogDetBoundChallenge.cross_strict, `LogDetBoundChallenge.conditional_rows, `LogDetBoundChallenge.cross_entry_pos, `LogDetBoundChallenge.sister_floor, `LogDetBoundChallenge.cross_formula, `LogDetBoundChallenge.quadratic_expand, `LogDetBoundChallenge.conditional_floor, `LogDetBoundChallenge.conditional_block_nonneg, `LogDetBoundChallenge.conditional_block_strict, `LogDetBoundChallenge.symmetric_positive, `LogDetBoundChallenge.average_strict, `LogDetBoundChallenge.average_bilinear, `LogDetBoundChallenge.average_marginal, `LogDetBoundChallenge.positive_marginal, `LogDetBoundChallenge.average_block, `LogDetBoundChallenge.average_symmetry, `LogDetBoundChallenge.average_trace, `LogDetBoundChallenge.average_pair_positive, `LogDetBoundChallenge.average_pair_order, `LogDetBoundChallenge.entry_integrable, `LogDetBoundChallenge.site_integrable, `LogDetBoundChallenge.network_rows, `LogDetBoundChallenge.network_total, `LogDetBoundChallenge.network_ceiling, `LogDetBoundChallenge.network_cross_strict, `LogDetBoundChallenge.network_entry_pos, `LogDetBoundChallenge.network_block_nonneg, `LogDetBoundChallenge.network_block_strict, `LogDetBoundChallenge.network_positive, `LogDetBoundChallenge.network_separation, `LogDetBoundChallenge.unit_rigidity, `LogDetBoundChallenge.one_le_det_of_sub_one_posSemidef, `LogDetBoundChallenge.schur_rigidity, `LogDetBoundChallenge.block_schur, `LogDetBoundChallenge.block_equality, `LogDetBoundChallenge.strict_block_bound, `LogDetBoundChallenge.strict_ceiling, `LogDetBoundChallenge.distance_interval, `LogDetBoundChallenge.normalize_interval, `LogDetBoundChallenge.network_determinants, `LogDetBoundChallenge.network_distances, `LogDetBoundChallenge.normalized_triangle_strict, `LogDetBoundChallenge.attempt_range, `LogDetBoundChallenge.attempt_min, `LogDetBoundChallenge.path_draw, `LogDetBoundChallenge.path_law, `LogDetBoundChallenge.population_law, `LogDetBoundChallenge.population_marginal, `LogDetBoundChallenge.population_triangle, `LogDetBoundChallenge.triangle_range, `LogDetBoundChallenge.factor_positive, `LogDetBoundChallenge.whiten, `LogDetBoundChallenge.determinant_order, `LogDetBoundChallenge.inverse_order, `LogDetBoundChallenge.shift_identity, `LogDetBoundChallenge.add_ratio, `LogDetBoundChallenge.determinant_blend, `LogDetBoundChallenge.chord_product, `LogDetBoundChallenge.eigen_shift, `LogDetBoundChallenge.determinant_chord, `LogDetBoundChallenge.rises_trans, `LogDetBoundChallenge.rises_positive, `LogDetBoundChallenge.rises_det, `LogDetBoundChallenge.blend_rises, `LogDetBoundChallenge.blend_between, `LogDetBoundChallenge.ratio_interval, `LogDetBoundChallenge.ratio_order, `LogDetBoundChallenge.coordinate_ratio, `LogDetBoundChallenge.tree_range, `LogDetBoundChallenge.blend_chord, `LogDetBoundChallenge.balanced_range, `LogDetBoundChallenge.skew_product, `LogDetBoundChallenge.skew_range, `LogDetBoundChallenge.mean_norm, `LogDetBoundChallenge.contrast_norm, `LogDetBoundChallenge.contrast_zero, `LogDetBoundChallenge.projector_rank, `LogDetBoundChallenge.mean_projector, `LogDetBoundChallenge.fast_projector, `LogDetBoundChallenge.orthogonal_pair, `LogDetBoundChallenge.kernel_det, `LogDetBoundChallenge.kernel_sum, `LogDetBoundChallenge.generator_action, `LogDetBoundChallenge.generator_trace, `LogDetBoundChallenge.generator_row, `LogDetBoundChallenge.generator_symmetry, `LogDetBoundChallenge.generator_positive, `LogDetBoundChallenge.rate_witness, `LogDetBoundChallenge.exp_eigenmatrix, `LogDetBoundChallenge.exp_generator, `LogDetBoundChallenge.pair_modes, `LogDetBoundChallenge.ratio_modes, `LogDetBoundChallenge.kernel_mean, `LogDetBoundChallenge.decay_integrable, `LogDetBoundChallenge.population_ratio, `LogDetBoundChallenge.mode_integral, `LogDetBoundChallenge.stretch_integral, `LogDetBoundChallenge.mode_inverse, `LogDetBoundChallenge.age_order, `LogDetBoundChallenge.age_positive, `LogDetBoundChallenge.mode_root, `LogDetBoundChallenge.age_average, `LogDetBoundChallenge.mode_bounds, `LogDetBoundChallenge.mode_order, `LogDetBoundChallenge.between_bounds, `LogDetBoundChallenge.tree_markers, `LogDetBoundChallenge.tree_witness, `LogDetBoundChallenge.skew_markers, `LogDetBoundChallenge.skew_witness, `LogDetBoundChallenge.tree_inside, `LogDetBoundChallenge.skew_inside, `LogDetBoundChallenge.stretch_bounds, `LogDetBoundChallenge.hybrid_bounds, `LogDetBoundChallenge.triangle_inside, `LogDetBoundChallenge.stretch_limit, `LogDetBoundChallenge.early_limit, `LogDetBoundChallenge.early_rate, `LogDetBoundChallenge.triangle_markers, `LogDetBoundChallenge.triangle_witness, `LogDetBoundChallenge.top_ratio, `LogDetBoundChallenge.balanced_peak, `LogDetBoundChallenge.top_continuous, `LogDetBoundChallenge.balanced_continuous, `LogDetBoundChallenge.balanced_parameters, `LogDetBoundChallenge.balanced_arm, `LogDetBoundChallenge.balanced_witness, `LogDetBoundChallenge.product_chord, `LogDetBoundChallenge.balanced_bracket, `LogDetBoundChallenge.balanced_inside, `LogDetBoundChallenge.raw_ranges, `LogDetBoundChallenge.coordinate_order, `LogDetBoundChallenge.coordinate_equal, `LogDetBoundChallenge.coordinate_one, `LogDetBoundChallenge.coordinate_sum, `LogDetBoundChallenge.distances_iff, `LogDetBoundChallenge.cone_scale, `LogDetBoundChallenge.coordinate_half, `LogDetBoundChallenge.normalized_iff, `LogDetBoundChallenge.triangle_simplex, `LogDetBoundChallenge.expect_nonneg, `LogDetBoundChallenge.expect_sum, `LogDetBoundChallenge.expect_square_sum, `LogDetBoundChallenge.expect_square_add, `LogDetBoundChallenge.sum_same_or_other, `LogDetBoundChallenge.score_second_moment, `LogDetBoundChallenge.nonneg_of_nat_quadratics, `LogDetBoundChallenge.replicated_block_nonnegative, `LogDetBoundChallenge.bilinear_single, `LogDetBoundChallenge.replicated_symmetric, `LogDetBoundChallenge.replicated_block_posSemidef, `LogDetBoundChallenge.replicated_schur_posSemidef, `LogDetBoundChallenge.replicated_principal_minor_nonnegative, `LogDetBoundChallenge.replicated_determinant_bound, `LogDetBoundChallenge.replicated_det_pos, `LogDetBoundChallenge.replicated_logDet_bound, `LogDetBoundChallenge.normalized_sister_le_half, `LogDetBoundChallenge.beyond_half_not_replicable]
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

#verify_logdetbound
