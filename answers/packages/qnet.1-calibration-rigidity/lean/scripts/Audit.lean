module
public meta import Lean.Elab.Command
import all QuartetCalibration
import all QuartetCalibration.AliasDefs
import all QuartetCalibration.Aliasing
import all QuartetCalibration.Block
import all QuartetCalibration.Comparison
import all QuartetCalibration.CutDefs
import all QuartetCalibration.Cuts
import all QuartetCalibration.Defs
import all QuartetCalibration.Geometry
import all QuartetCalibration.Main
import all QuartetCalibration.Minimum
import all QuartetCalibration.Risk
import all QuartetCalibration.RiskDefs
import all QuartetCalibration.Series
import all QuartetCalibration.SiteDefs
import all QuartetCalibration.Solution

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
  [("lem:private", ``QuartetCalibration.displays_corner_iff),
   ("lem:private", ``QuartetCalibration.support_corner),
   ("lem:private", ``QuartetCalibration.profile_corner),
   ("lem:private", ``QuartetCalibration.profile_spike),
   ("lem:private", ``QuartetCalibration.profile_add),
   ("lem:private", ``QuartetCalibration.profile_mul),
   ("lem:private", ``QuartetCalibration.profile_zero_of_inactive),
   ("thm:extract", ``QuartetCalibration.missing_resolution),
   ("thm:extract", ``QuartetCalibration.cut_identity),
   ("thm:extract", ``QuartetCalibration.path_identity),
   ("thm:extract", ``QuartetCalibration.zero_alternative),
   ("thm:extract", ``QuartetCalibration.nonneg_internal),
   ("thm:extract", ``QuartetCalibration.recover_internal),
   ("thm:extract", ``QuartetCalibration.recover_profile),
   ("thm:extract", ``QuartetCalibration.extract_lipschitz),
   ("thm:extract", ``QuartetCalibration.uniform_quartet),
   ("cor:split", ``QuartetCalibration.split_minimum),
   ("cor:split", ``QuartetCalibration.split_stability),
   ("cor:split", ``QuartetCalibration.gap_row),
   ("cor:split", ``QuartetCalibration.gap_upper),
   ("prop:pool", ``QuartetCalibration.pooled_gap),
   ("prop:likelihood", ``QuartetCalibration.persistent_gap),
   ("prop:likelihood", ``QuartetCalibration.posterior_bound),
   ("prop:likelihood", ``QuartetCalibration.lost_weight),
   ("lem:block", ``QuartetCalibration.productMass_total),
   ("lem:block", ``QuartetCalibration.productLaw),
   ("lem:block", ``QuartetCalibration.partial_product),
   ("lem:block", ``QuartetCalibration.block_mean),
   ("lem:block", ``QuartetCalibration.centered_second_moment),
   ("lem:block", ``QuartetCalibration.block_variance),
   ("lem:block", ``QuartetCalibration.block_moment),
   ("lem:series", ``QuartetCalibration.sample_mean),
   ("lem:series", ``QuartetCalibration.sample_bias),
   ("lem:series", ``QuartetCalibration.sample_second),
   ("thm:locus", ``QuartetCalibration.mixture_sum),
   ("thm:locus", ``QuartetCalibration.mixture_estimate),
   ("thm:locus", ``QuartetCalibration.locus_guarantee),
   ("lem:robust", ``QuartetCalibration.group_error),
   ("lem:robust", ``QuartetCalibration.median_error),
   ("lem:parity", ``QuartetCalibration.signed_difference),
   ("lem:parity", ``QuartetCalibration.moment_match),
   ("lem:parity", ``QuartetCalibration.side_masses),
   ("lem:parity", ``QuartetCalibration.word_match),
   ("thm:alias", ``QuartetCalibration.power_difference_nonneg),
   ("thm:alias", ``QuartetCalibration.series_differences),
   ("thm:alias", ``QuartetCalibration.alias_gap),
   ("thm:alias", ``QuartetCalibration.unavoidable_error),
   ("lem:paths", ``QuartetCalibration.overlap_base),
   ("lem:paths", ``QuartetCalibration.overlap_to_base),
   ("lem:paths", ``QuartetCalibration.base_ne_wrap),
   ("lem:paths", ``QuartetCalibration.shared_displays),
   ("lem:identity", ``QuartetCalibration.preservation_identity),
   ("lem:identity", ``QuartetCalibration.calibration_on_split),
   ("thm:main", ``QuartetCalibration.common_corner),
   ("thm:main", ``QuartetCalibration.common_active),
   ("thm:main", ``QuartetCalibration.common_additive),
   ("thm:main", ``QuartetCalibration.nnreal_additive_linear),
   ("thm:main", ``QuartetCalibration.calibration_rigidity),
   ("cor:diag", ``QuartetCalibration.diagonal_rigidity),
   ("prop:four", ``QuartetCalibration.four_support_sparse),
   ("prop:four", ``QuartetCalibration.uniform_preserves_four),
   ("prop:examples", ``QuartetCalibration.square_fails),
   ("prop:examples", ``QuartetCalibration.saturation_fails),
   ("thm:loss", ``QuartetCalibration.weighted_loss_identifies),
   ("thm:loss", ``QuartetCalibration.loss_nonneg),
   ("thm:loss", ``QuartetCalibration.weighted_loss_minimizer)]

elab "#verify_quartetcalibration" : command => do
  let env ← getEnv
  let included : List Name := [`QuartetCalibration, `QuartetCalibration.AliasDefs, `QuartetCalibration.Aliasing, `QuartetCalibration.Block, `QuartetCalibration.Comparison, `QuartetCalibration.CutDefs, `QuartetCalibration.Cuts, `QuartetCalibration.Defs, `QuartetCalibration.Geometry, `QuartetCalibration.Main, `QuartetCalibration.Minimum, `QuartetCalibration.Risk, `QuartetCalibration.RiskDefs, `QuartetCalibration.Series, `QuartetCalibration.SiteDefs, `QuartetCalibration.Solution]
  let required : List Name := [`QuartetCalibrationChallenge.displays_corner_iff, `QuartetCalibrationChallenge.support_corner, `QuartetCalibrationChallenge.profile_corner, `QuartetCalibrationChallenge.profile_spike, `QuartetCalibrationChallenge.profile_add, `QuartetCalibrationChallenge.profile_mul, `QuartetCalibrationChallenge.profile_zero_of_inactive, `QuartetCalibrationChallenge.missing_resolution, `QuartetCalibrationChallenge.cut_identity, `QuartetCalibrationChallenge.path_identity, `QuartetCalibrationChallenge.zero_alternative, `QuartetCalibrationChallenge.nonneg_internal, `QuartetCalibrationChallenge.recover_internal, `QuartetCalibrationChallenge.recover_profile, `QuartetCalibrationChallenge.extract_lipschitz, `QuartetCalibrationChallenge.uniform_quartet, `QuartetCalibrationChallenge.split_minimum, `QuartetCalibrationChallenge.split_stability, `QuartetCalibrationChallenge.gap_row, `QuartetCalibrationChallenge.gap_upper, `QuartetCalibrationChallenge.pooled_gap, `QuartetCalibrationChallenge.persistent_gap, `QuartetCalibrationChallenge.posterior_bound, `QuartetCalibrationChallenge.lost_weight, `QuartetCalibrationChallenge.productMass_total, `QuartetCalibrationChallenge.productLaw, `QuartetCalibrationChallenge.partial_product, `QuartetCalibrationChallenge.block_mean, `QuartetCalibrationChallenge.centered_second_moment, `QuartetCalibrationChallenge.block_variance, `QuartetCalibrationChallenge.block_moment, `QuartetCalibrationChallenge.sample_mean, `QuartetCalibrationChallenge.sample_bias, `QuartetCalibrationChallenge.sample_second, `QuartetCalibrationChallenge.mixture_sum, `QuartetCalibrationChallenge.mixture_estimate, `QuartetCalibrationChallenge.locus_guarantee, `QuartetCalibrationChallenge.group_error, `QuartetCalibrationChallenge.median_error, `QuartetCalibrationChallenge.signed_difference, `QuartetCalibrationChallenge.moment_match, `QuartetCalibrationChallenge.side_masses, `QuartetCalibrationChallenge.word_match, `QuartetCalibrationChallenge.power_difference_nonneg, `QuartetCalibrationChallenge.series_differences, `QuartetCalibrationChallenge.alias_gap, `QuartetCalibrationChallenge.unavoidable_error, `QuartetCalibrationChallenge.overlap_base, `QuartetCalibrationChallenge.overlap_to_base, `QuartetCalibrationChallenge.base_ne_wrap, `QuartetCalibrationChallenge.shared_displays, `QuartetCalibrationChallenge.preservation_identity, `QuartetCalibrationChallenge.calibration_on_split, `QuartetCalibrationChallenge.common_corner, `QuartetCalibrationChallenge.common_active, `QuartetCalibrationChallenge.common_additive, `QuartetCalibrationChallenge.nnreal_additive_linear, `QuartetCalibrationChallenge.calibration_rigidity, `QuartetCalibrationChallenge.diagonal_rigidity, `QuartetCalibrationChallenge.four_support_sparse, `QuartetCalibrationChallenge.uniform_preserves_four, `QuartetCalibrationChallenge.square_fails, `QuartetCalibrationChallenge.saturation_fails, `QuartetCalibrationChallenge.weighted_loss_identifies, `QuartetCalibrationChallenge.loss_nonneg, `QuartetCalibrationChallenge.weighted_loss_minimizer]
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

#verify_quartetcalibration
