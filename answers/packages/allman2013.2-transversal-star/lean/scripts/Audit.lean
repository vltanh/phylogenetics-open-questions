module
public meta import Lean.Elab.Command
import all TransversalSTAR
import all TransversalSTAR.Coalescent
import all TransversalSTAR.Counterexample
import all TransversalSTAR.Defs
import all TransversalSTAR.Finite
import all TransversalSTAR.Multiplicity
import all TransversalSTAR.Projection
import all TransversalSTAR.Pruning
import all TransversalSTAR.Range
import all TransversalSTAR.Sampling
import all TransversalSTAR.Selection
import all TransversalSTAR.Solution
import all TransversalSTAR.Weights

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
  [("lem:path", ``TransversalSTAR.depth_after_literal_pruning),
   ("lem:path", ``TransversalSTAR.prunedDepth_eq_eventDepth),
   ("thm:formula", ``TransversalSTAR.oriented_mean),
   ("thm:formula", ``TransversalSTAR.projection_formula),
   ("thm:formula", ``TransversalSTAR.star_literal_average),
   ("thm:formula", ``TransversalSTAR.star_formula),
   ("thm:formula", ``TransversalSTAR.uniformChoice_normalized),
   ("thm:formula", ``TransversalSTAR.uniformChoice_region),
   ("lem:range", ``TransversalSTAR.pruned_range),
   ("lem:range", ``TransversalSTAR.star_range),
   ("lem:skip", ``TransversalSTAR.skip_pair_eq),
   ("lem:skip", ``TransversalSTAR.fast_avoid),
   ("thm:law", ``TransversalSTAR.pushforward_expectation),
   ("thm:law", ``TransversalSTAR.mean_from_common_restriction_law),
   ("thm:law", ``TransversalSTAR.fixed_restrictions),
   ("thm:law", ``TransversalSTAR.star_mean),
   ("thm:law", ``TransversalSTAR.weighted_common_mean),
   ("thm:law", ``TransversalSTAR.weight_mean),
   ("thm:outputs", ``TransversalSTAR.product_restrictions),
   ("thm:outputs", ``TransversalSTAR.output_law),
   ("thm:risk", ``TransversalSTAR.risk_decomposition),
   ("thm:risk", ``TransversalSTAR.risk_domination),
   ("thm:risk", ``TransversalSTAR.contrast_domination),
   ("thm:risk", ``TransversalSTAR.risk_strict_iff),
   ("lem:saving", ``TransversalSTAR.variance_saving),
   ("lem:weights", ``TransversalSTAR.weight_risk),
   ("lem:weights", ``TransversalSTAR.equal_normalized),
   ("lem:weights", ``TransversalSTAR.weight_squares),
   ("lem:weights", ``TransversalSTAR.weight_identity),
   ("thm:minimax", ``TransversalSTAR.robust_risk),
   ("thm:minimax", ``TransversalSTAR.robust_among_designs),
   ("thm:minimax", ``TransversalSTAR.no_downweight),
   ("cor:oracle", ``TransversalSTAR.oracle_weights),
   ("cor:oracle", ``TransversalSTAR.optimal_share),
   ("lem:margin", ``TransversalSTAR.triple_margin),
   ("thm:tail", ``TransversalSTAR.contrast_error),
   ("thm:tail", ``TransversalSTAR.triple_error_bound),
   ("thm:scalar", ``TransversalSTAR.witness_valid),
   ("thm:scalar", ``TransversalSTAR.witness_pruning_false),
   ("thm:scalar", ``TransversalSTAR.witness_pruning_true),
   ("thm:scalar", ``TransversalSTAR.witness_values),
   ("thm:scalar", ``TransversalSTAR.scalar_reweighting_impossible),
   ("lem:states", ``TransversalSTAR.root_first_merger),
   ("lem:states", ``TransversalSTAR.lineage_masses),
   ("thm:population", ``TransversalSTAR.single_pair_contrasts),
   ("thm:population", ``TransversalSTAR.duplicated_pair_contrast),
   ("thm:population", ``TransversalSTAR.mean_scalar_obstruction),
   ("thm:many", ``TransversalSTAR.merger_bounds),
   ("thm:many", ``TransversalSTAR.time_factor),
   ("thm:many", ``TransversalSTAR.positive_depth_gap),
   ("thm:many", ``TransversalSTAR.mismatch_from_depth_gap)]

elab "#verify_transversalstar" : command => do
  let env ← getEnv
  let included : List Name := [`TransversalSTAR,
    `TransversalSTAR.Coalescent,
    `TransversalSTAR.Counterexample,
    `TransversalSTAR.Defs,
    `TransversalSTAR.Finite,
    `TransversalSTAR.Multiplicity,
    `TransversalSTAR.Projection,
    `TransversalSTAR.Pruning,
    `TransversalSTAR.Range,
    `TransversalSTAR.Sampling,
    `TransversalSTAR.Selection,
    `TransversalSTAR.Solution,
    `TransversalSTAR.Weights]
  let required : List Name := [`TransversalSTARChallenge.literal_pruning_depth,
    `TransversalSTARChallenge.prunedDepth_eq_eventDepth,
    `TransversalSTARChallenge.oriented_mean,
    `TransversalSTARChallenge.occupancy_formula,
    `TransversalSTARChallenge.literal_star_average,
    `TransversalSTARChallenge.star_formula,
    `TransversalSTARChallenge.uniformChoice_normalized,
    `TransversalSTARChallenge.uniform_region_count,
    `TransversalSTARChallenge.pruned_range,
    `TransversalSTARChallenge.star_range,
    `TransversalSTARChallenge.skip_pair_eq,
    `TransversalSTARChallenge.fast_avoid,
    `TransversalSTARChallenge.restriction_expectation,
    `TransversalSTARChallenge.mean_from_common_restriction_law,
    `TransversalSTARChallenge.fixed_restrictions,
    `TransversalSTARChallenge.star_mean,
    `TransversalSTARChallenge.weighted_common_mean,
    `TransversalSTARChallenge.weight_mean,
    `TransversalSTARChallenge.product_restrictions,
    `TransversalSTARChallenge.output_law,
    `TransversalSTARChallenge.conditional_variance_identity,
    `TransversalSTARChallenge.risk_domination,
    `TransversalSTARChallenge.all_contrasts_improve,
    `TransversalSTARChallenge.risk_strict_iff,
    `TransversalSTARChallenge.variance_saving,
    `TransversalSTARChallenge.weight_risk,
    `TransversalSTARChallenge.equal_normalized,
    `TransversalSTARChallenge.weight_squares,
    `TransversalSTARChallenge.weight_identity,
    `TransversalSTARChallenge.robust_risk,
    `TransversalSTARChallenge.robust_among_designs,
    `TransversalSTARChallenge.no_downweight,
    `TransversalSTARChallenge.oracle_weights,
    `TransversalSTARChallenge.optimal_share,
    `TransversalSTARChallenge.triple_margin,
    `TransversalSTARChallenge.contrast_error,
    `TransversalSTARChallenge.triple_error_bound,
    `TransversalSTARChallenge.witness_valid,
    `TransversalSTARChallenge.witness_pruning_false,
    `TransversalSTARChallenge.witness_pruning_true,
    `TransversalSTARChallenge.witness_values,
    `TransversalSTARChallenge.no_scalar_correction,
    `TransversalSTARChallenge.root_first_merger,
    `TransversalSTARChallenge.lineage_masses,
    `TransversalSTARChallenge.single_pair_contrasts,
    `TransversalSTARChallenge.duplicated_pair_contrast,
    `TransversalSTARChallenge.mean_scalar_obstruction,
    `TransversalSTARChallenge.merger_bounds,
    `TransversalSTARChallenge.time_factor,
    `TransversalSTARChallenge.positive_depth_gap,
    `TransversalSTARChallenge.mismatch_from_depth_gap]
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

#verify_transversalstar
